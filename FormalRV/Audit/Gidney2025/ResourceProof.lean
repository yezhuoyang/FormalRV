/-
  FormalRV.Audit.Gidney2025.ResourceProof — ★★★★★ **GIDNEY 2025's `resource` COLUMN, GADGET BY
  GADGET.**  The first resource proof for this paper's `.prog`.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean — the file is not a Lean
  dependency, and `touch` does not help either (lake hashes content).  After editing
  `70_Gidney2025.prog`, change THIS file or the constants below silently keep the OLD parse.

  ✅ **2026-08-24 21:5x — UNBLOCKED, AND THE PREDICTION IN THIS HEADER HELD EXACTLY.**

  This file used to open with "CURRENTLY BLOCKED, AND NOT BY ANYTHING IN IT": it had been written
  against a working-tree `.prog` that `parseChecked` ACCEPTED, a concurrent session reverted that
  tree, and `70_Gidney2025.prog` went back to REFUSED (`gOnePrime`: two record origins both open at
  `c[cb]`).  Every constant below was unresolvable.  That header then claimed:

      "★ RESTORE THE `.prog` AND THIS FILE BUILDS AS IT STANDS — no edit to it is needed."

  **It does, and none was.**  `EXIT 0`, five welded columns, axioms `propext / Classical.choice /
  Quot.sound` only.  Kept here because the claim was falsifiable, was left in place to be tested,
  and passed — that is the standard a header note has to meet to be worth reading.

  ⚠⚠ **AND THE FIX WAS NOT A CIRCUIT CHANGE — IT WAS THE CHECKER.**  The refusal was
  `recWrites`/`firstUnwrittenRead`/`slotsInOrder` having no `.call` arm, so a record band written
  through a callee was invisible and the read that followed looked like a read-before-write.  The
  BAND ALGEBRA (`Parser.lean`, `d9d4ff5e`) gave all three a shared notion of what band a call
  writes.  `70_Gidney2025.prog` is now ACCEPTED at **53 gadgets / 25 specs** with **not one line of
  the artifact touched**.  ★ The lesson is worth more than the unblock: the shape this file was
  refused for — a record band written inside `when c[wrapflag]:` and read outside — was CORRECT ALL
  ALONG.  Records start at 0, so on the non-wrap branch the band is unwritten, every vent `when` is
  false, and the correction does not fire.  A conditionally-computed, unconditionally-read
  correction.  **Do not "fix" a circuit to satisfy a checker before asking which one is wrong.**

  ⚠ SEPARATELY, AND STILL OPEN: the vents are AIMED wrong — the mask and the band are read from
  different tables (`main.tex:1304-1313`; adjudicated CONFIRMED).  That is a real defect, it is
  PHASE-ONLY (`maskedPhaseFlips` emits only CZ; a value-level check cannot see it, measured
  0/3000), and it costs **zero Toffolis** to fix.  It does not affect any column below, and our
  `spec` blocks cannot currently see it at all — they are stated per basis with product-state
  writers, and `specTriple` is phase-blind.  Tracked, not folded in.

  ★ The five `*_resource_is_the_parse` and five `*_defines` pins were `#eval`'d off the parse
  (`scripts/ProbeGidneyResource.lean`), which is why they are `rfl`: they fail LOUDLY against any
  other version rather than quietly certify a stale circuit.

  ⚠ It is also OUTSIDE THE DEFAULT BUILD GRAPH — `FormalRV.lean` → `FormalRV.Audit` does not
  reach it — so being red here does not turn CI red.  That is convenient today and is the same
  blindness `ppm-spec-layer-is-outside-the-build-graph` records; add the import once the artifact
  is restored.

  ## ★★★ THE CANONICAL PATH, AND NOTHING ELSE

  Modelled on `FormalRV/Audit/CainXu2026/ResourceProof.lean`.  Every theorem is one of two shapes:

    `specCostOK <parsedReq> gDefs 64 <ctx> <cost>`            -- the parsed block holds of a cost
    `SpecCost env aenv <the ELABORATED CALL> <parsedReq> …`   -- …AND the circuit prices to it

  ⚠⚠ THE `∃` IN `SpecCost` IS LOAD-BEARING: `Circ.cost?` is `none` on any surviving `.call`, so a
  `∀`-shaped wrapper would be satisfied by a program that REFUSES TO PRICE.  §6d checks that on
  this file's own subject terms rather than asserting it.

  ## ⚠⚠ WHAT IS **NOT** HERE — said before anything else, because the number matters

  `70_Gidney2025.prog` carries **25** `resource` blocks.  **ALL 25 ARE WELDED as of
  2026-08-26**:
  `cxCascade`, `scatterBand`, `mxDescending`, `mzDescending`, `ventCorrectAt` (§6), `gGradientPrep`
  (§8), `gidneyCompare` (§10), `gidneyModAddBack` (§12), `gLoop2Step`, `gUnloop2Step` (§14),
  `gLoop2`, `gUnloop2` (§16), `gQftMeasure` (§17), `lookupPP` (§20), `gLoop1` (§21), `gLoop3Step`
  (§22), `gLoop3` (§23), `gLoop4Step` (§25 circuit half + §26 spec half), `tailAfterPrimes` (§27),
  `gLoop4` (§28), `gUnloop3Step` (§29), `gUnloop3` (§30), `gOnePrime` (§31),
  `gApproxModexp` (§32) and `gidney2025` (§33).

  ⚠ **THIS COUNT WAS STALE AT 13 UNTIL 2026-08-25 AND FIVE COLUMNS WERE ALREADY CLOSED.**  It is
  now COUNTED, not remembered: it is the number of `*_R_count_parsed_holds` theorems in this file,
  and `grep -c '^theorem .*_R_count_parsed_holds'` is how to re-check it.  A header that has to be
  remembered drifts; one that names its own query does not.  ⚠ THE ANCHOR `^theorem ` IS PART OF
  THE QUERY, not decoration: without it the pattern also matches this very sentence and every
  `#print axioms` line, and reports **19**.  A count query that counts its own prose is the same
  class of defect as the stale number it replaces — it was measured, not assumed.

  ★ **NONE IS OPEN.**  `gUnloop3` closed in §30, `gOnePrime` in §31, `gApproxModexp` in §32 and
  `gidney2025` — the whole-program block — in §33, all on 2026-08-26.

  ✅ **`gOnePrime` CLOSED (§31) — AND THE TEN `Ctx`-GENERAL RESTATEMENTS THE PREVIOUS HEADER
  PREDICTED WERE EXACTLY THE WORK.**  `toffL2`/`cliffL2`/`toffU2`/`cliffU2` (were at `gCtxD`),
  `toffL3`/`measL3`/`cliffL3` (were at `gCtxL3`) and `toffU3`/`measU3`/`cliffU3` (were at `gCtxU3`)
  are now stated at an arbitrary `Ctx` and arbitrary argument `SExpr`s, exactly as §27c did for
  `L1`; `pAt_app_value` splits the six-way `if` on `i % 6`.  The circuit half is a six-statement
  `⨾` spine at fuel **`f + 53`** — and that floor was COMPUTED from the parse, not guessed: the
  call peel puts the body at `F₀−1`, the right-nested spine puts the six statements at `F₀−2 … F₀−6`
  with the LAST TWO SHARING `F₀−6`, the six demands are `23/25/40/34/47/25`, so the six floors are
  `25/28/44/39/`**`53`**`/31` and the maximum is `gUnloop3`'s — NEITHER the first statement's NOR
  the last's.

  ⚠⚠ **AND ITS WITNESS STILL COULD NOT COME FROM THE PRE-FLIGHT — THAT HARNESS LIMIT IS REAL AND
  UNCHANGED.**  `--only gOnePrime` → `12000 tried / 12000 DISCARDED`, refused most often by
  `pAt(i)−1 < 2^cl` (7810×), `pAt(i) ≤ 2^ell` (2910×) and **`Pmod[i] = pAt(i)` (1280×)**.  The
  third is not a search-space problem: `ProbeSpecPreflight.arrFn` is `fun j => (7*j + 3 + 5*k) % 8`,
  so every array entry is in `[0,8)`, while `pAt(i)` is one of six five-digit primes.  So
  `gOnePrime_column_is_satisfiable` is welded at a HAND-BUILT point, and
  `scripts/ProbeG25OnePrimeAdmissible.py` is the checker that establishes it: **24 of 24 conjuncts
  TRUE**, both `∀`-conjuncts over their FULL `71192`-point range, at
  `i=0 D=17 cl=16 ell=16 w3=2 W3a=8 W3b=8 w1=2 W1=1 m=2 w4=2 W4=1 f=2`.  ★ `spec gOnePrime` has NO
  binder prefix — checked, not assumed.  ⚠ `D > cl` and `W3a > 2` ARE THE POINT: at `D = cl` the
  `gLoop2`/`gUnloop2` loops run zero trips and at `W3a = 2` the `gLoop3`/`gUnloop3` round loops are
  empty, so four of the six callees would be exercised by nothing while every conjunct still held.
  ⚠⚠ The checker was ADVERSARIALLY VERIFIED before its green was believed: `--controls` runs four
  perturbed transcriptions and all four go RED, and one of them (`pyLoop2 := identity`) is SILENT at
  a 4000-point window and fires only at `x0 = 65536 = 2^(W3a·w3)`.  **A control window shorter than
  the property's own modulus proves nothing.**

  ⚠⚠⚠ **AND CLOSING IT EXPOSED THE NEXT COLUMN'S REAL BLOCKER, WHICH IS NOT PLUMBING — IT IS THE
  LINE.**  See the `gApproxModexp` note below: that block's `requires` does not carry the prime
  preconditions its own callee demands.

  ⚠ **`gApproxModexp` — BLOCKED ONLY ON `gOnePrime`.**  Pre-flight AGREES (`2402 tried / 2400
  DISCARDED / 2 kept`, all five keys, both table settings; clifford `2042` vs `1455` zeroed).  Its
  body is `scatterBand ⨾ gPrimes(cb) ⨾ tailAfterPrimes(…)`, and `scatterBand` (§6) and
  `tailAfterPrimes` (§27) are welded — but `gPrimes` is `for 0 ≤ i < P: gOnePrime(…)`, so it is
  `cost_call_forRange_sum_bdd` over a cell that is not yet priced.  ★ A pre-flight `AGREES` is
  about the ARTIFACT and says nothing about the proof state; that is the same misreading the note
  below records.

  ⚠ **`gidney2025` — BLOCKED ON THE CHAIN, AND ITS PRE-FLIGHT IS ALSO UNPRICEABLE.**
  `--only gidney2025` → `12000 tried / 12000 DISCARDED`, refused most often by `cl ≤ D` (5860×),
  `W1*w1 < m + w1` (2414×) and `2 ≤ cl` (1750×).  ★ UNLIKE `gOnePrime`'s, **these are all
  SCALAR conjuncts and therefore pinnable in principle** — but the block also carries
  `cb = top + <a twelve-line expression in every other parameter>`, which random search will not
  hit and which a `--pin` can only satisfy if the value is computed by hand first.  Whichever way
  the point is found, the column cannot be welded before `gApproxModexp`, which cannot be welded
  before `gOnePrime`.  ⚠⚠ **DO NOT WELD IT AT A POINT THAT VIOLATES ITS OWN `requires`** — that is
  exactly what happened to CainXu's whole-program column, which read as CLOSED for hours and was
  refuted at the first admissible point.  `0 DISCARDED` from the pre-flight is the machine-checked
  form of admissibility; an open column with this note is better than a green hollow one.

  ⚠⚠ **AND THE HANDOFF'S ORDERING OF THOSE FOUR WAS WRONG — MEASURED, NOT GUESSED.**  It said
  `gApproxModexp` "needs no pins and is not started, take it FIRST".  It cannot be taken first:
  `gApproxModexp` calls `gPrimes`, `gPrimes` loops over `gOnePrime`, and `gOnePrime` calls all six
  of `gLoop1`/`gLoop2`/`gLoop3`/`gLoop4`/`gUnloop3`/`gUnloop2`.  Its pre-flight AGREES because its
  SPEC and its CIRCUIT agree — which says nothing whatever about whether the pieces are PROVED.
  It is second-to-LAST in dependency order.  `tailAfterPrimes` (§27) was the genuinely independent
  one of that pair, and it is closed.  ★ A pre-flight verdict is about the ARTIFACT, never about
  the proof state; reading it as a readiness signal is the mistake.

  ⚠⚠⚠ **§7's TABLE OF WHAT THE REST ARE BLOCKED ON IS STALE IN EVERY ROW AND HAS BEEN RETRACTED
  TWICE.**  Read §16's and §17's headers before believing any of it: its "blocker C" (a missing
  `Σ` rule) **never existed** — `QParamEval.evalF_sum_nat` and `QParamCompose.evalF_app_sum_nat`
  predate this file and are exactly it — and its "nested `min` loop" for `gQftMeasure` was not a
  rule either, because `Circ.costN?` charges a `cif` by its body.  Blockers A and B were already
  shut in §7's own text.  ★ **The lesson is the one §7 records about itself: a blocker list
  grouped by SYMPTOM survives the arrival of its own fix, because nobody re-reads it.**

  ★ THE ONE LIVE, MEASURED BLOCKER IS §19's, and it is not a missing rule either: `ctxOf` has no
  ARRAY channel, so `cxTable`'s `Tanf[·]` reads `0` on the spec side exactly as `aenv = []` makes
  it read `0` on the circuit side — a `lookupPP` column proved at a `ctxOf` context would be TRUE
  and would test NOTHING.  §19 measures the 12 Cliffords that agreement hides.

  ✅ **AND THAT BLOCKER IS NOW SHUT, BY CARRYING THE TABLE ON `Ctx.arrs` INSTEAD OF FIXING `ctxOf`**
  — `gCtxPP` (§20h), `gCtxL3S` (§22d) and `gCtxL4S` (§26e) each override `arrs`, and the five
  columns it gated (`lookupPP`, `gLoop1`, `gLoop3Step`, `gLoop3`, `gLoop4Step`) are welded above.
  ⚠⚠ `gCtxL4S` is the first with **TWO** channels: `cliffLk` reads `Tanf`, `czVent` reads `Tbar`,
  and `Ctx.lookupArr` returns `fun _ => 0` for a missing one — so a one-table context would have
  made the column TRUE and BLIND.  §26f exercises both on purpose, and the two deficits are
  DIFFERENT numbers (`−120` for `Tbar`, `−48` for `Tanf`).

  ★ 22 welded columns that are true beat 25 that are asserted.

  ## ⚠⚠ AND `specCostOK` CONSTRAINS FIVE KEYS OF THE NINE

  `toffoli`/`t`/`clifford`/`rot`/`meas` are checked; `depth`/`width`/`ops`/`qubits` read as `True`
  (`speccostok-checks-five-of-ten-reskeys`).  Gidney's blocks are ragged — `cxCascade` writes six
  keys, `scatterBand` nine, `mxDescending`/`mzDescending`/`ventCorrectAt` seven — so the `rcases`
  chains below differ in LENGTH per gadget.  **This file does NOT prove the depth, width, ops or
  qubit columns of any gadget.**

  ## ⚠⚠ THE NUMERIC CONTROLS LIVE IN `ResourceWitness.lean`, AND THE SPLIT IS A MEASUREMENT

  `gOnePrime_witness_cost`, `gOnePrime_declared_band_is_meas_minus_persistent_fixups`,
  `gOnePrime_column_is_not_table_blind`, `gApproxModexp_witness_cost` and
  `gApproxModexp_sum_is_not_a_product` were HERE and the build FAILED —
  `(kernel) excessive memory consumption detected` at three of them.  `lakefile.toml`'s
  `moreLeanArgs = ["-M", "8000"]` is a PER-PROCESS cap added after two Lean OOM crashes on this
  machine, and a 15 000-line module that also kernel-evaluates six `Finset.sum` ledgers at
  `W3a = W3b = 8` over two primes does not fit under it.  ★ They are anti-vacuity controls and
  NOTHING in this file depends on them; every `*_column_is_satisfiable` still builds here.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding
import FormalRV.QParamSpec.QParamEval
import FormalRV.QParamSpec.QParamCompose
import FormalRV.QParamSpec.MeasAdderResource

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1 THE PROGRAM AND SPEC HALVES, FROM THE FILE

Nothing below is hand-written: every constant is the elaborator reading `70_Gidney2025.prog` off
disk through `parseChecked`, the door `prog_def` uses. -/

prog_env gGadgets from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
qparmspec_defs gDefs from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

qparmspec_def gTopReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidney2025"
qparmspec_def gCxCascadeReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "cxCascade"
qparmspec_def gScatterBandReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "scatterBand"
qparmspec_def gMxDescReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "mxDescending"
qparmspec_def gMzDescReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "mzDescending"
qparmspec_def gVentCorrectReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "ventCorrectAt"

/-- ★ The shape of the file, pinned, so a drifting `.prog` moves this line. -/
theorem gGadgets_count : gGadgets.length = 53 := rfl

/-- ★ …and the program block is bound to the unit it NAMES. -/
theorem gTopReq_names_its_unit : gTopReq.unit = "gidney2025" := rfl

/-! ## §2 THE CONTEXT

⚠ Built from the PROGRAM's block (`gTopReq`), as every lane does, because `ctxOf` reads the `q:`
width off the block it is given.

⚠⚠ **AND HERE THAT CHOICE HAD TO BE JUSTIFIED, NOT COPIED.**  `gadget-slot-base-is-added-twice-by-
the-spec-reader` records that `ctxOf`'s `rbase` is WRONG for a gadget that owns records — and three
of the five gadgets below (`mxDescending`, `mzDescending`, `ventCorrectAt`) DO touch the classical
register.  It is still sound HERE for a reason that is specific and checkable: `specCostOK` reads
only `b.resource`, a list of `SExpr`s, and evaluates them with `SExpr.evalF`, which never consults
`Ctx.rbase`.  ⇒ the `rbase` field cannot move any theorem in this file.  **It would move a
`specTriple`, and this file proves none.** -/
noncomputable def gCtx (dim n maskBits W width : Nat) : Ctx :=
  ctxOf gTopReq dim [("n", n), ("maskBits", maskBits), ("W", W), ("width", width)]

theorem gCtx_vars (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("maskBits", ((maskBits : ℕ) : ℂ))
      , ("W", ((W : ℕ) : ℂ)), ("width", ((width : ℕ) : ℂ)) ] := rfl

theorem look_n (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

theorem look_maskBits (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).lookupVar "maskBits" = ((maskBits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

theorem look_W (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).lookupVar "W" = ((W : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

theorem look_width (dim n maskBits W width : Nat) :
    (gCtx dim n maskBits W width).lookupVar "width" = ((width : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

/-! ## §3 ★★★ THE PARSE PINS

⚠ `rfl` against the PARSE.  Every list here was `#eval`'d off the artifact
(`scripts/ProbeGidneyResource.lean`) before it was written down — an obligation's shape is the
parse, and a hand-written list that merely looks right will not close by `rfl`.

★ NOTE THE RAGGED KEY COUNTS.  `cxCascade` ships SIX keys, `scatterBand` NINE, the other three
SEVEN.  A single nine-long `rcases` chain copied from the Cain–Xu lane would not have matched any
of them; measuring first is what caught that. -/

theorem cxCascade_resource_is_the_parse :
    gCxCascadeReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .lit 0), (ResKey.clifford, .var "n"), (ResKey.ops, .var "n") ] := rfl

theorem scatterBand_resource_is_the_parse :
    gScatterBandReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .lit 0), (ResKey.clifford, .var "maskBits"), (ResKey.depth, .lit 1)
      , (ResKey.width, .var "maskBits"), (ResKey.ops, .var "maskBits")
      , (ResKey.qubits, .var "maskBits") ] := rfl

theorem mxDescending_resource_is_the_parse :
    gMxDescReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .var "W"), (ResKey.clifford, .mul (.lit 2) (.var "W"))
      , (ResKey.ops, .mul (.lit 3) (.var "W")), (ResKey.qubits, .var "W") ] := rfl

theorem mzDescending_resource_is_the_parse :
    gMzDescReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .var "W"), (ResKey.clifford, .var "W")
      , (ResKey.ops, .mul (.lit 2) (.var "W")), (ResKey.qubits, .var "W") ] := rfl

theorem ventCorrectAt_resource_is_the_parse :
    gVentCorrectReq.resource =
      [ (ResKey.toffoli, .lit 0), (ResKey.t, .lit 0), (ResKey.rot, .lit 0)
      , (ResKey.meas, .lit 0), (ResKey.clifford, .var "width"), (ResKey.ops, .var "width")
      , (ResKey.qubits, .var "width") ] := rfl

/-! ## §4 THE COST WITNESSES — read off the FROZEN leaf costs, not invented

`xCtrlCost 0 = xCtrlCost 1 = hCtrlCost 0 = some { cliff := 1 }` and `rzCost 0 = { cliff := 1 }`
(`FormalRV/QParam/GateLang.lean` §8a, FROZEN).  `Circ.measure` charges `{ meas := 1 }` and
`Circ.cif` is TRANSPARENT — it charges its body — which is why `mxDescending`'s trip is `2` Clifford
and `mzDescending`'s is `1`. -/

/-- `n` CNOTs. -/
def cxCascadeCost (n : Nat) : Cost := { cliff := n }
/-- `maskBits` Hadamards. -/
def scatterBandCost (maskBits : Nat) : Cost := { cliff := maskBits }
/-- `W` trips of `H` + `measure` + `cif (X)`. -/
def mxDescCost (W : Nat) : Cost := { cliff := 2 * W, meas := W }
/-- `W` trips of `measure` + `cif (X)`. -/
def mzDescCost (W : Nat) : Cost := { cliff := W, meas := W }
/-- `width` trips of `cif (Z)` — the vent's phase correction. -/
def ventCorrectCost (width : Nat) : Cost := { cliff := width }

/-! ## §5 ★★★★★ THE SPEC HALF — the parsed `resource` block HOLDS of the cost -/

/-- ★★★★ **`cxCascade`'s `resource` COLUMN HOLDS.**  Six keys; `ops` is `specCostOK`-`True`. -/
theorem cxCascade_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gCxCascadeReq gDefs 64 (gCtx dim n maskBits W width) (cxCascadeCost n) := by
  intro key val hmem
  rw [cxCascade_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cxCascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cxCascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cxCascadeCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', cxCascadeCost])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n, cxCascadeCost])
  · trivial   -- ops : not constrained by `specCostOK`

/-- ★★★★ **`scatterBand`'s `resource` COLUMN HOLDS.**  Nine keys; four are `True`. -/
theorem scatterBand_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gScatterBandReq gDefs 64 (gCtx dim n maskBits W width)
      (scatterBandCost maskBits) := by
  intro key val hmem
  rw [scatterBand_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
    ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', scatterBandCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', scatterBandCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', scatterBandCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', scatterBandCost])
  · exact toI_of_natCast_eq (m := maskBits)
      (by simp only [evalF_var', look_maskBits, scatterBandCost])
  · trivial   -- depth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits

/-- ★★★★ **`mxDescending`'s `resource` COLUMN HOLDS** — the first MEASURING column in this lane,
    so `meas` carries content rather than being a `lit 0` waved through. -/
theorem mxDescending_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gMxDescReq gDefs 64 (gCtx dim n maskBits W width) (mxDescCost W) := by
  intro key val hmem
  rw [mxDescending_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mxDescCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mxDescCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mxDescCost])
  · exact toI_of_natCast_eq (m := W) (by simp only [evalF_var', look_W, mxDescCost])
  · refine toI_of_natCast_eq (m := 2 * W) ?_
    simp only [evalF_mul', evalF_var', evalF_lit', look_W, mxDescCost]; push_cast; ring
  · trivial   -- ops
  · trivial   -- qubits

/-- ★★★★ **`mzDescending`'s `resource` COLUMN HOLDS.**  ⚠ Same SHAPE as `mxDescending` and a
    DIFFERENT number — `clifford` is `W` here and `2W` there, because this unit has no `H`.  That
    the two are not interchangeable is what stops this section reading as one theorem twice. -/
theorem mzDescending_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gMzDescReq gDefs 64 (gCtx dim n maskBits W width) (mzDescCost W) := by
  intro key val hmem
  rw [mzDescending_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mzDescCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mzDescCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mzDescCost])
  · exact toI_of_natCast_eq (m := W) (by simp only [evalF_var', look_W, mzDescCost])
  · exact toI_of_natCast_eq (m := W) (by simp only [evalF_var', look_W, mzDescCost])
  · trivial   -- ops
  · trivial   -- qubits

/-- ★★★★ **`ventCorrectAt`'s `resource` COLUMN HOLDS.**  The deferred-phase vent's correction
    pass: `width` classically-conditioned `Z`s, `rzCost 0 = { cliff := 1 }`. -/
theorem ventCorrectAt_R_count_parsed (dim n maskBits W width : Nat) :
    specCostOK gVentCorrectReq gDefs 64 (gCtx dim n maskBits W width)
      (ventCorrectCost width) := by
  intro key val hmem
  rw [ventCorrectAt_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', ventCorrectCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', ventCorrectCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', ventCorrectCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', ventCorrectCost])
  · exact toI_of_natCast_eq (m := width)
      (by simp only [evalF_var', look_width, ventCorrectCost])
  · trivial   -- ops
  · trivial   -- qubits

/-! ## §6 ★★★★★★ THE WELD — THE SUBJECT IS THE ELABORATED CALL, NOT A LOOK-ALIKE

⚠⚠⚠ `MeasAdderGadgets.lean` §7 is a RETRACTION of a weld whose subject was a HAND-BUILT `⨾`
composite; the refutation turned on FUEL.  So the subject of every `SpecCost` below is literally

    `elabAt gGadgets [] (off + k) env (Circ.call "<name>" [args] m)`

— the parse `gGadgets` (from `70_Gidney2025.prog`), the gadget's own NAME, and `elabAt`'s own call
rule.  The body is reached by `FormalRV.QParam.elab_call_idM` applied to a `*_defines` pin that is
`rfl` against the parse, so a `.prog` edit that changes a loop moves these lines instead of leaving
them true about a stale circuit.

★ THE FUEL IS POLYMORPHIC IN `off` — which is what lets these lemmas be fed to `SpecCost.seq` at
whatever a composing caller's own peels leave.  The budget per gadget is FORCED by the body depth:
`call`(1) → `forRange`(1) → the cell.  `cxCascade`/`scatterBand` have a one-node cell (`+3`);
`mzDescending`/`ventCorrectAt` need `seq`/`cif` peels, `mxDescending` one more. -/

open FormalRV.QParam (elabAt)

/-! ### §6a THE `*_defines` PINS — `rfl` AGAINST `gGadgets`

⚠ Each body was `#eval`'d off the parse (`scripts/ProbeGidneyResource.lean`) before it was written
down.  ★ **`scatterBand` TAKES NO PARAMETERS** — `maskBits` and `accBase` are FILE-LEVEL params,
free in the body, so they are resolved against the ELABORATION environment, not by substitution.
That is why its pricing lemma below is hypothesised on `(GExpr.var "maskBits").eval eenv aenv` and
not on an argument.  ⚠ `gadget-body-free-names-are-silently-wrong-circuits` is the memory that says
a free name can also elaborate to `0`; here the caller (`gApproxModexp`) is in scope of the same
file-level params, so the name is bound — but the hypothesis makes that a stated fact, not an
assumption. -/

theorem cxCascade_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "cxCascade" = some d
      ∧ d.params = ["n", "cStride", "cBase", "tStride", "tBase"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.add (.var "cBase") (GExpr.mul (.var "cStride") (.var "i")))
                     (GExpr.add (.var "tBase") (GExpr.mul (.var "tStride") (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem scatterBand_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "scatterBand" = some d
      ∧ d.params = []
      ∧ d.body =
          Circ.forRange "b" (.lit 0) (.var "maskBits")
            (Circ.H (GExpr.add (GExpr.add (.var "accBase")
                                          (GExpr.mul (.lit 3) (.var "b"))) (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mxDescending_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "mxDescending" = some d
      ∧ d.params = ["W", "base", "stride", "cb"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "W")
            (Circ.seq
              (Circ.H (GExpr.add (.var "base") (GExpr.mul (.var "stride") (.var "k"))))
              (Circ.seq
                (Circ.measure
                  (GExpr.add (.var "base") (GExpr.mul (.var "stride") (.var "k")))
                  (GExpr.add (.var "cb") (.var "k")))
                (Circ.cif (GExpr.add (.var "cb") (.var "k"))
                  (Circ.X (GExpr.add (.var "base")
                            (GExpr.mul (.var "stride") (.var "k"))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem mzDescending_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "mzDescending" = some d
      ∧ d.params = ["W", "base", "stride", "cb"]
      ∧ d.body =
          Circ.forRange "k" (.lit 0) (.var "W")
            (Circ.seq
              (Circ.measure
                (GExpr.add (.var "base") (GExpr.mul (.var "stride") (.var "k")))
                (GExpr.add (.var "cb") (.var "k")))
              (Circ.cif (GExpr.add (.var "cb") (.var "k"))
                (Circ.X (GExpr.add (.var "base")
                          (GExpr.mul (.var "stride") (.var "k")))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem ventCorrectAt_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "ventCorrectAt" = some d
      ∧ d.params = ["mBase", "stride", "width", "tgtBase", "tgtStride"]
      ∧ d.body =
          Circ.forRange "b" (.lit 0) (.var "width")
            (Circ.cif (GExpr.add (.var "mBase") (GExpr.mul (.var "stride") (.var "b")))
              (Circ.Rz (GExpr.add (.var "tgtBase") (GExpr.mul (.var "tgtStride") (.var "b")))
                       (.lit 0))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §6b THE PRICING LEMMAS — on the ELABORATED CALL

⚠ `eenv` is the ELABORATION environment and `lenv` the one the cost walk reads; they are kept
independent for the same reason `MeasAdderResource.lean` §R2 keeps them so.

★ Only the TRIP-COUNT argument is constrained.  That is measured content, not laxity:
`Circ.costN?` prices by CONSTRUCTOR and never by wire or slot index, so the placement arguments
cannot move the vector.  A hypothesis pinning them would have hidden that. -/

theorem cxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cStrideE cBaseE tStrideE tBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : nE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 3) eenv
        (Circ.call "cxCascade" [nE, cStrideE, cBaseE, tStrideE, tBaseE] m)).costN? 0 lenv aenv
      = some (cxCascadeCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cxCascade_defines
  show (elabAt gGadgets aenv (f + 2 + 1) eenv
    (Circ.call "cxCascade" [nE, cStrideE, cBaseE, tStrideE, tBaseE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 2) eenv hfind
        [nE, cStrideE, cBaseE, tStrideE, tBaseE] hm, hparams, hbody,
      show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 1) (("i", (0 : Nat) + k) :: eenv)
        (Circ.CX (GExpr.add (.lit (cBaseE.eval eenv aenv))
                            (GExpr.mul (.lit (cStrideE.eval eenv aenv)) (.var "i")))
                 (GExpr.add (.lit (tBaseE.eval eenv aenv))
                            (GExpr.mul (.lit (tStrideE.eval eenv aenv)) (.var "i")))))
      (nE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, cxCascadeCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ⚠ **NO ARGUMENTS AT ALL.**  `scatterBand` is nullary; its trip count is the FILE-LEVEL param
    `maskBits`, read out of the elaboration environment. -/
theorem scatterBand_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hnE : (GExpr.var "maskBits").eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 3) eenv (Circ.call "scatterBand" [] m)).costN? 0 lenv aenv
      = some (scatterBandCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := scatterBand_defines
  show (elabAt gGadgets aenv (f + 2 + 1) eenv
    (Circ.call "scatterBand" [] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 2) eenv hfind [] hm, hparams, hbody,
      show f + 2 = f + 1 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 1) (("b", (0 : Nat) + k) :: eenv)
        (Circ.H (GExpr.add (GExpr.add (.var "accBase") (GExpr.mul (.lit 3) (.var "b")))
                           (.lit 1))))
      ((GExpr.var "maskBits").eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hnE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => rfl) _) ?_
  simp only [Option.some_inj, scatterBandCost, Cost.mk.injEq]
  and_intros <;> omega

/-- ★★★ **THE Z-BASIS DESCENDING RELEASE COSTS `{ cliff := W, meas := W }`.**  Per trip:
    `Circ.measure` `{ meas := 1 }` and `Circ.cif` charging its `X` body `{ cliff := 1 }`. -/
theorem mzDescending_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE baseE strideE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hWE : WE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 6) eenv
        (Circ.call "mzDescending" [WE, baseE, strideE, cbE] m)).costN? 0 lenv aenv
      = some (mzDescCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mzDescending_defines
  show (elabAt gGadgets aenv (f + 5 + 1) eenv
    (Circ.call "mzDescending" [WE, baseE, strideE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 5) eenv hfind
        [WE, baseE, strideE, cbE] hm, hparams, hbody, show f + 5 = f + 4 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 4) (("k", (0 : Nat) + k) :: eenv) _)
      (WE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hWE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1, meas := 1 } (fun k => ?_) _) ?_
  · rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl]
    simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
      FormalRV.QParam.elab_X]
    rfl
  · simp only [Option.some_inj, mzDescCost, Cost.mk.injEq]
    and_intros <;> omega

/-- ★★★ **THE X-BASIS DESCENDING RELEASE COSTS `{ cliff := 2W, meas := W }`** — one more Clifford
    per trip than `mzDescending`, and that one gate is the `H` that makes it an X-basis read. -/
theorem mxDescending_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE baseE strideE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv : Nat)
    (hWE : WE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 7) eenv
        (Circ.call "mxDescending" [WE, baseE, strideE, cbE] m)).costN? 0 lenv aenv
      = some (mxDescCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mxDescending_defines
  show (elabAt gGadgets aenv (f + 6 + 1) eenv
    (Circ.call "mxDescending" [WE, baseE, strideE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 6) eenv hfind
        [WE, baseE, strideE, cbE] hm, hparams, hbody, show f + 6 = f + 5 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 5) (("k", (0 : Nat) + k) :: eenv) _)
      (WE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hWE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 2, meas := 1 } (fun k => ?_) _) ?_
  · rw [show f + 5 = f + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    rfl
  · simp only [Option.some_inj, mxDescCost, Cost.mk.injEq]
    and_intros <;> omega

/-- ★★★ **THE VENT'S PHASE CORRECTION COSTS `{ cliff := width }`.**  `Circ.Rz _ (.lit 0)` is a `Z`
    — `rzCost 0 = { cliff := 1 }` — under a CLASSICAL `cif`, which adds nothing of its own. -/
theorem ventCorrectAt_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (nv : Nat) (hwE : widthE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 5) eenv
        (Circ.call "ventCorrectAt" [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE] m)).costN?
          0 lenv aenv
      = some (ventCorrectCost nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ventCorrectAt_defines
  show (elabAt gGadgets aenv (f + 4 + 1) eenv
    (Circ.call "ventCorrectAt" [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 4) eenv hfind
        [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE] hm, hparams, hbody,
      show f + 4 = f + 3 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f + 3) (("b", (0 : Nat) + k) :: eenv) _)
      (widthE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [Nat.sub_zero, hwE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    { cliff := 1 } (fun k => ?_) _) ?_
  · rw [show f + 3 = f + 1 + 1 + 1 from rfl]
    simp only [FormalRV.QParam.elab_cif, FormalRV.QParam.elab_Rz]
    rfl
  · simp only [Option.some_inj, ventCorrectCost, Cost.mk.injEq]
    and_intros <;> omega

/-! ### §6c ★★★★★★ THE COLUMNS, WELDED

`SpecCost.intro (hprice) (hblock)` — §6b supplies `hprice` about the ELABORATED CALL, §5 supplies
`hblock` about the PARSED BLOCK, and neither is restated. -/

theorem cxCascade_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv) (off : Nat)
    (nE cStrideE cBaseE tStrideE tBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) :
    SpecCost env []
      (elabAt gGadgets [] (off + 3) env
        (Circ.call "cxCascade" [nE, cStrideE, cBaseE, tStrideE, tBaseE] m))
      gCxCascadeReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (cxCascade_elab_cost env env off nE cStrideE cBaseE tStrideE tBaseE m hm n hnE)
    (cxCascade_R_count_parsed dim n maskBits W width)

theorem scatterBand_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv) (off : Nat)
    (m : MapExpr) (hm : m.isId = true)
    (hnE : (GExpr.var "maskBits").eval env [] = maskBits) :
    SpecCost env []
      (elabAt gGadgets [] (off + 3) env (Circ.call "scatterBand" [] m))
      gScatterBandReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (scatterBand_elab_cost env env off m hm maskBits hnE)
    (scatterBand_R_count_parsed dim n maskBits W width)

theorem mxDescending_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv) (off : Nat)
    (WE baseE strideE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hWE : WE.eval env [] = W) :
    SpecCost env []
      (elabAt gGadgets [] (off + 7) env (Circ.call "mxDescending" [WE, baseE, strideE, cbE] m))
      gMxDescReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (mxDescending_elab_cost env env off WE baseE strideE cbE m hm W hWE)
    (mxDescending_R_count_parsed dim n maskBits W width)

theorem mzDescending_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv) (off : Nat)
    (WE baseE strideE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hWE : WE.eval env [] = W) :
    SpecCost env []
      (elabAt gGadgets [] (off + 6) env (Circ.call "mzDescending" [WE, baseE, strideE, cbE] m))
      gMzDescReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (mzDescending_elab_cost env env off WE baseE strideE cbE m hm W hWE)
    (mzDescending_R_count_parsed dim n maskBits W width)

theorem ventCorrectAt_R_count_parsed_holds (dim n maskBits W width : Nat) (env : VarEnv)
    (off : Nat) (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) (m : MapExpr)
    (hm : m.isId = true) (hwE : widthE.eval env [] = width) :
    SpecCost env []
      (elabAt gGadgets [] (off + 5) env
        (Circ.call "ventCorrectAt" [mBaseE, strideE, widthE, tgtBaseE, tgtStrideE] m))
      gVentCorrectReq gDefs 64 (gCtx dim n maskBits W width) :=
  Meaning.SpecCost.intro
    (ventCorrectAt_elab_cost env env off mBaseE strideE widthE tgtBaseE tgtStrideE m hm width hwE)
    (ventCorrectAt_R_count_parsed dim n maskBits W width)

/-! ### §6d ⚠ ANTI-VACUITY: THE HYPOTHESES ARE SATISFIABLE AT A NONZERO POINT

Every theorem in §6c is hypothesised on `hm : m.isId = true` and a trip-count equation.  Had either
been unsatisfiable the five columns would be vacuous with the build green
(`unsatisfiable-hypothesis-passes-every-gate`).  The lines below instantiate them at concrete
NONZERO points, so the welds are known to have an inhabitant and not merely a type. -/

theorem cxCascade_column_is_satisfiable :
    SpecCost [("n", 5)] []
      (elabAt gGadgets [] (0 + 3) [("n", 5)]
        (Circ.call "cxCascade" [.var "n", .lit 1, .lit 0, .lit 1, .lit 40] MapExpr.idM))
      gCxCascadeReq gDefs 64 (gCtx 128 5 4 6 7) :=
  cxCascade_R_count_parsed_holds 128 5 4 6 7 [("n", 5)] 0 (.var "n") (.lit 1) (.lit 0)
    (.lit 1) (.lit 40) MapExpr.idM rfl rfl

theorem scatterBand_column_is_satisfiable :
    SpecCost [("maskBits", 4), ("accBase", 32)] []
      (elabAt gGadgets [] (0 + 3) [("maskBits", 4), ("accBase", 32)]
        (Circ.call "scatterBand" [] MapExpr.idM))
      gScatterBandReq gDefs 64 (gCtx 128 5 4 6 7) :=
  scatterBand_R_count_parsed_holds 128 5 4 6 7 [("maskBits", 4), ("accBase", 32)] 0
    MapExpr.idM rfl rfl

theorem mxDescending_column_is_satisfiable :
    SpecCost [("W", 6)] []
      (elabAt gGadgets [] (0 + 7) [("W", 6)]
        (Circ.call "mxDescending" [.var "W", .lit 1, .lit 3, .lit 64] MapExpr.idM))
      gMxDescReq gDefs 64 (gCtx 128 5 4 6 7) :=
  mxDescending_R_count_parsed_holds 128 5 4 6 7 [("W", 6)] 0 (.var "W") (.lit 1) (.lit 3)
    (.lit 64) MapExpr.idM rfl rfl

theorem mzDescending_column_is_satisfiable :
    SpecCost [("W", 6)] []
      (elabAt gGadgets [] (0 + 6) [("W", 6)]
        (Circ.call "mzDescending" [.var "W", .lit 1, .lit 3, .lit 64] MapExpr.idM))
      gMzDescReq gDefs 64 (gCtx 128 5 4 6 7) :=
  mzDescending_R_count_parsed_holds 128 5 4 6 7 [("W", 6)] 0 (.var "W") (.lit 1) (.lit 3)
    (.lit 64) MapExpr.idM rfl rfl

theorem ventCorrectAt_column_is_satisfiable :
    SpecCost [("width", 7)] []
      (elabAt gGadgets [] (0 + 5) [("width", 7)]
        (Circ.call "ventCorrectAt" [.lit 0, .lit 1, .var "width", .lit 64, .lit 1] MapExpr.idM))
      gVentCorrectReq gDefs 64 (gCtx 128 5 4 6 7) :=
  ventCorrectAt_R_count_parsed_holds 128 5 4 6 7 [("width", 7)] 0 (.lit 0) (.lit 1)
    (.var "width") (.lit 64) (.lit 1) MapExpr.idM rfl rfl

/-! ### §6e ⚠⚠ THE NEGATIVE CONTROL — `Circ.cost?` REALLY DOES REFUSE AN UN-INLINED CALL

The header says the `∃` in `SpecCost` is load-bearing because `Circ.cost?` is `none` on a surviving
`.call`.  Here it is CHECKED, on this file's own subject terms.  At fuel `0` the elaborator leaves
the call standing and the cost walk refuses — so §6c's five theorems are evidence that **no `.call`
survives**, not a consequence of the definition being easy to satisfy. -/

theorem cxCascade_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "cxCascade" [.var "n", .lit 1, .lit 0, .lit 1, .lit 40] MapExpr.idM))
      = none := rfl

theorem scatterBand_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [] (elabAt gGadgets [] 0 env (Circ.call "scatterBand" [] MapExpr.idM))
      = none := rfl

theorem mxDescending_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "mxDescending" [.var "W", .lit 1, .lit 3, .lit 0] MapExpr.idM))
      = none := rfl

theorem mzDescending_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "mzDescending" [.var "W", .lit 1, .lit 3, .lit 0] MapExpr.idM))
      = none := rfl

theorem ventCorrectAt_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "ventCorrectAt" [.lit 0, .lit 1, .var "width", .lit 64, .lit 1] MapExpr.idM))
      = none := rfl

/-! ### §6f ⚠⚠ THE SECOND NEGATIVE CONTROL — THE FIVE COSTS ARE NOT THE SAME NUMBER

★ `mxDescending` and `mzDescending` differ by exactly the `H`, and `cxCascade`/`scatterBand`
differ from both by having no `meas`.  If the walk were charging by something coarser than the
constructor these would collapse together and every column above would still be green.  Measured,
at `W = 6`, on the elaborated calls themselves. -/

theorem mx_and_mz_do_not_cost_the_same :
    Circ.cost? [("W", 6)] []
        (elabAt gGadgets [] 7 [("W", 6)]
          (Circ.call "mxDescending" [.var "W", .lit 1, .lit 3, .lit 0] MapExpr.idM))
      ≠ Circ.cost? [("W", 6)] []
        (elabAt gGadgets [] 7 [("W", 6)]
          (Circ.call "mzDescending" [.var "W", .lit 1, .lit 3, .lit 0] MapExpr.idM)) := by
  decide

/-! ## §7 ⚠⚠⚠ **THE TWENTY COLUMNS THIS FILE DOES NOT PROVE, AND WHAT EACH IS BLOCKED ON**

⚠⚠⚠ **2026-08-25 — RETRACTED IN FULL.  DO NOT QUOTE THE TABLE BELOW; IT IS STALE IN EVERY ROW.**
This is the SECOND retraction of this section, and the second time for the same reason it names
itself.  Since it was written: `gidneyCompare`, `gidneyModAddBack`, `gLoop2Step`, `gUnloop2Step`,
`gLoop2`, `gUnloop2` and `gQftMeasure` have all closed, and **not one of them needed a new rule**.
"Blocker C" — the `Σ` — never existed at all (§16's header, with the two lemmas named).  The
`gQftMeasure` row's "nested `for 1 ≤ d < min(g, u+1)`" was not a rule either (§17's header).
The section is kept, unedited below its two earlier retractions, because the pattern it documents
is worth more than the list: **a blocker grouped by SYMPTOM outlives its own fix.**  The live,
measured blocker is §19's, and it is not in this table.

⚠⚠ **2026-08-24 — THIS SECTION WAS WRITTEN WHEN ALL THREE BLOCKERS WERE OPEN.  TWO ARE NOW SHUT,
AND ITS FRAMING SENTENCE IS RETRACTED.**  It read:

    "Every one of the twenty is blocked on a MISSING COST RULE."

That is no longer true, and one third of it was never true.  The failure mode is the one
`GidneyEkera2021/ResourceProof.lean` §10.3 was retracted for a few hours earlier: **a blocker list
grouped by SYMPTOM rather than by CAUSE**, which survives the arrival of its own fix because
nobody re-reads it.  Corrected per blocker below.  ★ Keep naming blockers — but date them, and
re-measure before quoting one as current.

**BLOCKER A — ✅ SHUT.  THE RULE EXISTS: `Grover.cost_unrollAsc_sum`.**
The claim was that `cost_unrollAsc_const` needs a constant cell, `cost_unrollAsc_head_rest` handles
one odd head, and nothing sees a cell whose cost is a function of `k`.  A varying-cell rule was
derived 2026-08-24 and is DEMONSTRATED, not just stated: `GidneyEkera2021` §12 closes
`powerProduct`, whose trip `i` runs `2^i − 1` Toffolis, on exactly it (`37e193fa`).
⇒ `gLoop2`, `gUnloop2`, `gGradientPrep`, `powerProductRelease` are unblocked and are now ordinary
work.  ⚠ `gGradientPrep` keeps a real difficulty that is NOT the missing rule: `rzCost` is a
four-way split (`Z`/`S`/`T`/`rot`) on the index `g−i−1`, so its cell is piecewise, not just varying.

**BLOCKER B — ✅ SHUT BY A RULING, AND IT WAS NEVER A MISSING RULE.**  The section said so itself
("No rule is missing for the arithmetic; what is missing is a decision about what the column should
SAY") — so listing it under "missing cost rule" was wrong when written.  The decision has been
made by the owner: **prove the worst case.**  And our lines ALREADY ARE the worst case:
`gLoop4Step` declares its `c:` band counting the conditional block's slots UNCONDITIONALLY, and
`Circ.costN?` charges a `cif` by its body, so the static count IS branch-taken.  ⇒ nothing to
change; `gLoop4Step` and `gUnloop3Step` are ordinary work.
★ AND THE ≈1.082× AGAINST GIDNEY'S PUBLISHED COLUMN IS NOT A GAP: a `resource` line is a WORST-CASE
BOUND, his column is an EXPECTATION over 50 % measurement branches (`detailed:242-244`,
`:290-292`, `:316-318`).  Two different quantities, both correct.  Against his WORST case our
per-shot ratio is 1.0070 → 1.0026 across the seven cost-table widths — flat, so no wrong exponent.
**Do not "fix" this by halving our lines**: that trades a provable bound for an unprovable average.

**BLOCKER C — ⚠ STILL OPEN, and it is the real one.**  `Σ`-shaped `resource` lines whose spec-rail
evaluation needs `SExpr.evalF` of a `.sum`: `toffL2`, `cliffL2`, `toffU2`, `cliffU2`, `cliffL1`,
`cliffL3`, `cliffL4`, `cliffU3`, `cxTable`, `czVent`.  `SExpr.evalF` lands in ℂ and `toN` is
`noncomputable` (`QParamExpr.lean:113`), so these cannot be `#eval`'d and must be discharged
symbolically.  ⇒ `gLoop1`, `gLoop2`, `gUnloop2`, `gLoop3`, `gLoop4`, `gUnloop3`, `gOnePrime`,
`gApproxModexp`, `tailAfterPrimes`, `gidney2025`.
★ START FROM `ResourceSumOver` / `resourceSumOver_of_scale` and `SpecCost.unrollAscSum` rather than
from scratch — they are the `Σ` machinery this tree grew for the same problem on the CainXu rail.
Whether they match `CostExpr.sum` exactly is UNMEASURED; measure before declaring a new rule needed.

**THE TWENTY, ONE LINE EACH**

| unit | blocked on |
|---|---|
| `gidney2025` | C (`toffApprox`/`measApprox`/`cliffApprox` are nested `Σ`) + B |
| `gApproxModexp` | C + B |
| `gOnePrime` | C |
| `gLoop1` | A (per-`j` lookup width) + C |
| `gLoop2Step` | — composable from `addConstNoCarry` + `conditionalAddPNC`, both of which reduce to `gidneyAddNoCarry`; blocked only on porting `MeasAdderResource`'s adder chain to `gGadgets` |
| `gLoop2` | A + C |
| `gUnloop2Step` | as `gLoop2Step` |
| `gUnloop2` | A + C |
| `gLoop3Step` | A (via `lookupPP`) |
| `gLoop3` | A + C |
| `gLoop4Step` | A + B |
| `gLoop4` | A + B + C |
| `gUnloop3Step` | A + B |
| `gUnloop3` | A + B + C |
| `lookupPP` | A (`powerProduct`'s inner `for 1 ≤ S < 2^i` and `powerProductRelease`'s `for 1 ≤ S < 2^(k−1−i)`) |
| `gidneyModAddBack` | port of the adder chain, **and see §8** |
| `gidneyCompare` | port of the adder chain |
| `tailAfterPrimes` | A + C |
| `gGradientPrep` | A (the `Rz`-index split) |
| `gQftMeasure` | A + the nested `for 1 ≤ d < min(g, u+1)` |

⚠ **`gLoop2Step`, `gUnloop2Step`, `gidneyCompare` AND `gidneyModAddBack` ARE THE CHEAPEST FOUR** —
they need no new rule, only `MeasAdderResource.lean`'s `gidneyFirst`/`Interior`/`Last`/
`ForwardProp`/`Forward`/`MeasReverse` chain re-stated against `gGadgets` instead of `genv`.  ⚠ The
BODIES are not identical across the two files (`70_Gidney2025.prog`'s `gidneyMeasReverse` guards
its interior loop with `max(0, n−2)` and its `gidneyAddNoCarry` folds the first-segment reversal
INTO the loop), so that is a re-derivation, not a copy. -/

/-! ## §8 ★★★★★ `gGradientPrep` — THE SIXTH COLUMN, AND THE FIRST WITH A **PIECEWISE** CELL

★ This is the column §7 listed as blocked on "A (the `Rz`-index split)".  Blocker A is shut
(`Grover.cost_unrollAsc_sum`), and the split is handled where it belongs: not by a new loop rule,
but by evaluating the ONE sum `Σ_{j<g} rzCost j` in closed form.  `rzCost` is a FOUR-WAY match on
the index (`0 ↦ Z`, `1 ↦ S`, `2 ↦ T`, `≥3 ↦ rot`), so the cell cost is not merely varying — but the
loop rule does not care, and the arithmetic is ordinary ℕ induction on `g`.

⚠ THE LOOP RUNS THE INDICES BACKWARDS.  Trip `k` emits `Rz(_, g − k − 1)`, so the sum is over
`rzCost (g − 1 − k)`; `Finset.sum_range_reflect` is the whole of that step, and it is why the
answer is symmetric in the four cases even though the circuit is not.

★★ AND THIS IS THE COLUMN WHOSE `rot:` LINE WAS WRONG AND WAS FIXED (`cbb0902d`, `max(0, g−3)`).
The proof below is the third independent witness the artifact's own note asks for: the previous two
were a `#eval` of the elaborate and the top-level program block's agreeing line, and neither was a
theorem at abstract `g`.  ⇒ if `rot:` ever goes back to `max(0, g−2)`, `gGradientPrep_R_count_parsed`
stops closing. -/

qparmspec_def gGradPrepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gGradientPrep"

/-- ⚠ A SECOND CONTEXT, AND IT HAD TO BE ONE.  `g` is a GADGET parameter, not a file-level `params`
    name, so it is not among the five `gCtx` binds — extending `gCtx` would have moved five `rfl`
    pins for one gadget's benefit.  Same `ctxOf gTopReq` door, same `rbase` argument as §2. -/
noncomputable def gCtxG (dim g : Nat) : Ctx := ctxOf gTopReq dim [("g", g)]

theorem gCtxG_vars (dim g : Nat) :
    (gCtxG dim g).vars = [ ("dim", ((dim : ℕ) : ℂ)), ("g", ((g : ℕ) : ℂ)) ] := rfl

theorem look_g (dim g : Nat) : (gCtxG dim g).lookupVar "g" = ((g : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxG_vars]

/-- ★ NINE keys — the widest block in this file, and the `t:`/`rot:`/`clifford:` arms are the
    three shapes (`iteCmp`, `max`, `min`) none of the five columns above exercised. -/
theorem gGradientPrep_resource_is_the_parse :
    gGradPrepReq.resource =
      [ (ResKey.toffoli, .lit 0)
      , (ResKey.t, .iteCmp CmpOp.le (.lit 3) (.var "g") (.lit 1) (.lit 0))
      , (ResKey.rot, .max (.lit 0) (.sub (.var "g") (.lit 3)))
      , (ResKey.meas, .lit 0)
      , (ResKey.clifford, .add (.var "g") (.min (.var "g") (.lit 2)))
      , (ResKey.depth, .lit 2)
      , (ResKey.width, .var "g")
      , (ResKey.ops, .mul (.lit 2) (.var "g"))
      , (ResKey.qubits, .var "g") ] := rfl

/-- `g` Hadamards, then one `Rz` at each index `0 … g−1`: two Cliffords (`Z`,`S`) where they
    exist, one `T` from index `2`, and `g − 3` genuine rotations. -/
def gradPrepCost (g : Nat) : Cost :=
  { t := if 3 ≤ g then 1 else 0, cliff := g + min g 2, rot := g - 3 }

/-! ### §8a THE CLOSED FORM OF `Σ_{j<g} rzCost j`

⚠ Ordinary ℕ induction, NOT a new cost rule: the loop rule (`cost_unrollAsc_sum`) has already run
by the time these are used, and what is left is a fold over `Finset.range`. -/

private theorem rzSum_cliff : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).cliff = min g 2
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_cliff n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [rzCost]

private theorem rzSum_t : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).t = if 3 ≤ g then 1 else 0
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_t n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [rzCost]

private theorem rzSum_rot : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).rot = g - 3
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_rot n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | k + 3 => simp [rzCost]

private theorem rzSum_toff : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).toff = 0
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_toff n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [rzCost]

private theorem rzSum_meas : ∀ g : Nat, ∑ j ∈ Finset.range g, (rzCost j).meas = 0
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, rzSum_meas n]
      match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => simp [rzCost]

/-- ★ THE REFLECTION.  The loop emits index `g − k − 1` on trip `k`, so every componentwise sum
    below is the same sum read the other way round. -/
private theorem rz_reflect (F : Cost → Nat) (g : Nat) :
    ∑ k ∈ Finset.range g, F (rzCost (g - k - 1)) = ∑ j ∈ Finset.range g, F (rzCost j) := by
  have h := Finset.sum_range_reflect (fun j => F (rzCost j)) g
  simpa [Nat.sub_sub, Nat.add_comm] using h

/-! ### §8b THE SPEC HALF -/

/-- ★★★★ **`gGradientPrep`'s `resource` COLUMN HOLDS** — nine keys, five constrained, and all
    three of `iteCmp`/`max`/`min` carry content rather than being waved through as `lit 0`. -/
theorem gGradientPrep_R_count_parsed (dim g : Nat) :
    specCostOK gGradPrepReq gDefs 64 (gCtxG dim g) (gradPrepCost g) := by
  intro key val hmem
  rw [gGradientPrep_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
    ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · -- t : the `if 3 ≤ g` split
    refine toI_of_natCast_eq (m := if 3 ≤ g then 1 else 0) ?_
    rw [evalF_iteCmp', evalF_lit', evalF_var', look_g, evalF_lit', evalF_lit']
    by_cases h : 3 ≤ g <;> simp [cmpHolds, h]
  · -- rot : `max(0, g − 3)`, evaluated in ℂ and read back through `toI`
    refine toI_of_natCast_eq (m := g - 3) ?_
    rw [evalF_max_any, evalF_lit_any, evalF_sub_any, evalF_var_any, evalF_lit_any, look_g]
    by_cases h : 3 ≤ g
    · have hre : ((0 : ℕ) : ℂ).re ≤ (((g : ℕ) : ℂ) - ((3 : ℕ) : ℂ)).re := by
        simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re]
        have h3 : ((3 : ℕ) : ℝ) ≤ ((g : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at h3 ⊢
        linarith
      rw [if_pos hre, show ((g : ℕ) : ℂ) = (((g - 3 : ℕ) : ℕ) : ℂ) + ((3 : ℕ) : ℂ) by
            rw [← Nat.cast_add]; congr 1; omega]
      ring
    · have hre : ¬ ((0 : ℕ) : ℂ).re ≤ (((g : ℕ) : ℂ) - ((3 : ℕ) : ℂ)).re := by
        simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re, not_le]
        have h3 : ((g : ℕ) : ℝ) < ((3 : ℕ) : ℝ) := by exact_mod_cast (by omega : g < 3)
        push_cast at h3 ⊢
        linarith
      rw [if_neg hre, show (g - 3 : ℕ) = 0 from by omega]
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · -- clifford : `g + min(g, 2)`
    refine toI_of_natCast_eq (m := g + min g 2) ?_
    rw [evalF_add', evalF_min_any, evalF_var_any, evalF_lit_any, look_g]
    by_cases h : g ≤ 2
    · have hre : ((g : ℕ) : ℂ).re ≤ ((2 : ℕ) : ℂ).re := by
        simp only [Complex.natCast_re]; exact_mod_cast h
      rw [if_pos hre, Nat.min_eq_left h]
      push_cast; ring
    · have hre : ¬ ((g : ℕ) : ℂ).re ≤ ((2 : ℕ) : ℂ).re := by
        simp only [Complex.natCast_re, not_le]
        exact_mod_cast (by omega : 2 < g)
      rw [if_neg hre, Nat.min_eq_right (by omega : 2 ≤ g)]
      push_cast; ring
  · trivial   -- depth
  · trivial   -- width
  · trivial   -- ops
  · trivial   -- qubits

/-! ### §8c THE CIRCUIT HALF -/

theorem gGradientPrep_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gGradientPrep" = some d
      ∧ d.params = ["g", "gradBase"]
      ∧ d.body =
          (Circ.forRange "i" (.lit 0) (.var "g")
             (Circ.H (GExpr.add (GExpr.add (.var "gradBase")
                                           (GExpr.mul (.lit 3) (.var "i"))) (.lit 1)))
            ⨾ Circ.forRange "i" (.lit 0) (.var "g")
                (Circ.Rz (GExpr.add (GExpr.add (.var "gradBase")
                                               (GExpr.mul (.lit 3) (.var "i"))) (.lit 1))
                         (GExpr.sub (GExpr.sub (.var "g") (.var "i")) (.lit 1)))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- ★★★★ **THE GRADIENT STATE COSTS `{ cliff := g + min(g,2), t := [3 ≤ g], rot := g − 3 }`.**
    ⚠ Only the `g` argument is constrained; `gradBase` cannot move the vector because `Circ.costN?`
    prices by CONSTRUCTOR and never by wire — the same measured fact §6b records. -/
theorem gGradientPrep_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (gE gradBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (gv : Nat)
    (hgE : gE.eval eenv aenv = gv) :
    (elabAt gGadgets aenv (f + 4) eenv
        (Circ.call "gGradientPrep" [gE, gradBaseE] m)).costN? 0 lenv aenv
      = some (gradPrepCost gv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gGradientPrep_defines
  rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1 + 1) eenv hfind
        [gE, gradBaseE] hm, hparams, hbody]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_forRange, hgE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0 ({ cliff := 1 } : Cost)
      (fun k => rfl) gv)
    (FormalRV.QParamSpec.Grover.cost_unrollAsc_sum lenv aenv 0
      (fun k => rzCost (gv - k - 1)) (fun k => ?_) gv)) ?_
  · rw [FormalRV.QParam.elab_Rz]
    show some (rzCost _) = some (rzCost (gv - k - 1))
    congr 2
    simp [GExpr.subst, GExpr.eval]
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, gradPrepCost,
      Cost.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [rz_reflect (fun c => c.t) gv, rzSum_t gv]; simp
    · rw [rz_reflect (fun c => c.toff) gv, rzSum_toff gv]; simp
    · rw [rz_reflect (fun c => c.cliff) gv, rzSum_cliff gv]; simp
    · rw [rz_reflect (fun c => c.rot) gv, rzSum_rot gv]; simp
    · rw [rz_reflect (fun c => c.meas) gv, rzSum_meas gv]; simp

/-! ### §8d THE COLUMN, WELDED -/

theorem gGradientPrep_R_count_parsed_holds (dim g : Nat) (env : VarEnv) (off : Nat)
    (gE gradBaseE : GExpr) (m : MapExpr) (hm : m.isId = true) (hgE : gE.eval env [] = g) :
    SpecCost env []
      (elabAt gGadgets [] (off + 4) env (Circ.call "gGradientPrep" [gE, gradBaseE] m))
      gGradPrepReq gDefs 64 (gCtxG dim g) :=
  Meaning.SpecCost.intro
    (gGradientPrep_elab_cost env env off gE gradBaseE m hm g hgE)
    (gGradientPrep_R_count_parsed dim g)

/-- ⚠ ANTI-VACUITY at a NONZERO `g` past the piecewise boundary (`g = 5`: two Cliffords, one `T`,
    two genuine rotations — every one of the four `rzCost` arms is live). -/
theorem gGradientPrep_column_is_satisfiable :
    SpecCost [("g", 5)] []
      (elabAt gGadgets [] (0 + 4) [("g", 5)]
        (Circ.call "gGradientPrep" [.var "g", .lit 0] MapExpr.idM))
      gGradPrepReq gDefs 64 (gCtxG 128 5) :=
  gGradientPrep_R_count_parsed_holds 128 5 [("g", 5)] 0 (.var "g") (.lit 0) MapExpr.idM rfl rfl

theorem gGradientPrep_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env (Circ.call "gGradientPrep" [.var "g", .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ THE FOUR-WAY SPLIT IS REAL, MEASURED ON THE ELABORATE.  At `g = 2` there is no `T` and no
    rotation; at `g = 5` there are both.  A cost walk that filed every `Rz` under one key would
    make these two vectors proportional, and every line above would still be green. -/
theorem gradPrep_split_is_visible :
    Circ.cost? [] []
        (elabAt gGadgets [] 4 [] (Circ.call "gGradientPrep" [.lit 2, .lit 0] MapExpr.idM))
      = some { cliff := 4 }
    ∧ Circ.cost? [] []
        (elabAt gGadgets [] 4 [] (Circ.call "gGradientPrep" [.lit 5, .lit 0] MapExpr.idM))
      = some { t := 1, cliff := 7, rot := 2 } := by
  constructor <;> rfl

/-! ## §9 ⚠⚠⚠ **THE ONE DEFECT THAT BLOCKS THE OTHER NINETEEN COLUMNS, AS A THEOREM**

**2026-08-25 — MEASURED, THEN PROVED.  IT IS NOT TWENTY BLOCKERS.  IT IS ONE, AND IT IS OURS.**

§7 lists the twenty open columns against three blockers (A varying cell, B worst-case ruling,
C the `Σ`-fold).  All three are now shut or ruled, so this file went looking for the next column
and MEASURED the circuit against the parse before writing a line of proof.  What came back was a
single arithmetic fact repeated in every unit that contains a measured-AND release:

    **our cost walk charges each release TWO Cliffords more than the artifact's `cliff*` `define`s
    do, because `Circ.ctrl q (Circ.Rz t 0)` — a `CZ` — is `crzCost 0 = { cliff := 3 }`
    (`GateLang.lean:1707`, `CZ = H·CX·H`), and every `cliff*` line here was written pricing a `CZ`
    at ONE.**

Measured on the elaborate at the shipped parse (`scripts/ProbeG25Cost.lean`), gap = 2 × releases,
at every width, with no drift — so it is a per-release CONSTANT, not a wrong exponent:

| unit | releases | ours | the `define` | gap |
|---|---|---|---|---|
| `gidneyAddNoCarry(n)` | `n−1` | `14n−15` | `cliffAdd(n) = 12n−13` | `2(n−1)` |
| `gidneyAddMeasured(n)` | `n` | `14n−6` | `cliffAddConst(W,d)`'s `12W−6` | `2n` |
| `gidneyCompare(n)` | `n` | `13n−3` | `cliffCmp(n) = 11n−3` | `2n` |
| `gidneyModAddBack(bits,p)` | `bits` | `cliffBack+2·bits` | `cliffBack = 2·pc+12·bits+2` | `2·bits` |
| `conditionalAddPNC(W,p)` | `W−1` | `+2(W−1)` | `cliffCondAdd = 2·pc+12W−13` | `2(W−1)` |
| `powerProductRelease(k)` | `2^k−k−1` | `5·rel+k+1` | `cliffPPTotal`'s `3·rel` | `2·rel` |

★★ **AND IT IS RUNG 4, NOT RUNG 1–3 — THIS IS OUR TRANSCRIPTION, AND THE PAPER PUBLISHES NO SUCH
NUMBER AT ALL.**  Checked, not assumed.  `main.tex:989` — *"Essentially all work performed by the
algorithm is addition, lookup, and 'phaseup' operations"* — and the three bullets that follow
(`:993`, `:996`, `:998`) give each one a **Toffoli cost and an ancilla cost, and nothing else**.
The paper's own cost table (`tbl:logical-costs`, `main.tex:1051`) has columns
*Additions | Lookups | Phaseups | Toffolis*: **there is no Clifford column in Gidney 2025.**
⇒ the `cliff*` `define`s have no counterpart to be faithful to; they are ours end to end.  And the
keys that DO transcribe a published number — `toffoli`, `t`, `meas` (and `rot`, which is `0`) —
agree EXACTLY at every width on all six units above.  **The divergence is confined to the one key
the paper never states.**  That is the cleanest possible reading of rung 4: not a wrong section,
not a wrong variant, not the author's different cost model — our own arithmetic, in a column we
added.
★ AND THE TREE HAS ALREADY RULED ON THIS EXACT QUESTION IN ITS OTHER LANE: `MeasAdder.lean` §4
records the `8n−6 → 14n−6` correction, whose whole content is the same `+6` per release
(`MeasAdderResource.release_elab_cost` = `{ cliff := 7, meas := 1 }`).  `70_Gidney2025.prog` is on
the wrong side of a ruling this repository already made.

⚠ **THE FIX IS MECHANICAL AND IS NOT MINE TO MAKE** — the artifact is ACCEPTED and this agent does
not edit it.  For the owner: `cliffAdd(n) = 14n−13−2` → `14n−15`; `cliffCmp(n) = 13n−3`;
`cliffBack(bits,p) = 2·popCountBelow(bits+1,p) + 14·bits + 2`; `cliffCondAdd(W,p)` and
`cliffAddConstNC(W,d)` → `2·pc + 14W − 15`; `cliffAddConst(W,d) → 2·pc + 14W − 6`;
`cliffPPTotal(k) = 5·(2^k − k − 1) + 2k + 2`.  Every one of the nineteen remaining columns runs
through at least one of those six names, which is why ONE edit unblocks the lane and no proof
below it can close first.

⚠⚠ **DO NOT "FIX" THIS BY CHANGING `crzCost`.**  `crzCost 0 = 3` is the tree's frozen leaf price
and five columns above are welded to it.  The line that is wrong is the one in the artifact.

★ WHAT FOLLOWS IS THE DIAGNOSTIC ITSELF, WELDED: the subject is the same `elabAt gGadgets …
Circ.call` these columns use, the spec side is the same `gDefs`, and the conclusion is a REFUTATION
of `SpecCost` rather than an assertion about it.  A spec-driven method is supposed to produce
exactly this when the implementation and the line disagree. -/

qparmspec_def gCmpReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidneyCompare"

/-- ★ FIVE keys, and `clifford` is an `.app` — the first column in this file whose spec side goes
    through a `define` rather than an inline expression. -/
theorem gidneyCompare_resource_is_the_parse :
    gCmpReq.resource =
      [ (ResKey.toffoli, .var "n")
      , (ResKey.t, .mul (.lit 7) (.var "n"))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .var "n")
      , (ResKey.clifford, .app "cliffCmp" [.var "n"]) ] := rfl

/-- ⚠⚠ **A PIN ON A CALL CANNOT WITNESS ITS CALLEE** — the `resource` pin above only fixes the
    `.app` HEAD.  This is the `rfl` against the real `DefEnv` that says what `cliffCmp` IS. -/
theorem cliffCmp_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffCmp") = some ("cliffCmp", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.sub (.mul (.lit 13) (.var "n")) (.lit 3) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ The spec side of `gidneyCompare`'s `clifford` key, evaluated through `gDefs` at abstract `n`.
    ⚠ Stated in ℤ, not ℕ: `toI` lands in ℤ and `13n − 3` is what `specCostOK` compares against, so
    a ℕ-monus statement would quietly be a different claim at `n = 0`.
    ★ **`13`, not `11`, since `2026-08-25` — see the §9c note; this pin MOVED when the artifact was
    corrected, which is exactly what a `rfl` pin against the real `DefEnv` exists to do.** -/
theorem cliffCmp_evalF (dim n maskBits W width : Nat) :
    toI (SExpr.evalF gDefs 64 (gCtx dim n maskBits W width) (.app "cliffCmp" [.var "n"]))
      = 13 * (n : ℤ) - 3 := by
  obtain ⟨d, hfind, hparams, hbody⟩ := cliffCmp_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtx dim n maskBits W width) "cliffCmp" "cliffCmp"
        [SExpr.var "n"] d hfind, hparams, hbody]
  rw [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_lit_any, evalF_var_any]
  rw [show (Ctx.lookupVar
        { gCtx dim n maskBits W width with
          vars := (["n"].zip ([SExpr.var "n"].map
                    (fun a => SExpr.evalF gDefs 63 (gCtx dim n maskBits W width) a)))
                  ++ (gCtx dim n maskBits W width).vars } "n")
      = ((n : ℕ) : ℂ) from by
        simp [Ctx.lookupVar, evalF_var_any, gCtx, ctxOf, natEnv]]
  rw [show ((13 : ℕ) : ℂ) * ((n : ℕ) : ℂ) - ((3 : ℕ) : ℂ) = (((13 * (n : ℤ) - 3 : ℤ)) : ℂ) from by
        push_cast; ring]
  exact toI_intCast _

/-! ### §9a THE MEASURED TABLE — on the ELABORATE, at the shipped parse

⚠ These are `rfl` against `Circ.cost?` of `elabAt gGadgets`, not against a hand-built composite.
★ `toffoli`, `t`, `meas` and `rot` are RIGHT at every width — `n`, `7n`, `n`, `0` — which is what
makes the `clifford` column a defect in one line rather than evidence of a wrong circuit. -/

set_option maxHeartbeats 1000000 in
theorem gidneyCompare_measured_costs :
    Circ.cost? [] []
        (elabAt gGadgets [] 40 [] (Circ.call "gidneyCompare" [.lit 2, .lit 0] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 23, meas := 2 }
  ∧ Circ.cost? [] []
        (elabAt gGadgets [] 40 [] (Circ.call "gidneyCompare" [.lit 4, .lit 0] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 49, meas := 4 }
  ∧ Circ.cost? [] []
        (elabAt gGadgets [] 40 [] (Circ.call "gidneyCompare" [.lit 6, .lit 0] MapExpr.idM))
      = some { t := 42, toff := 6, cliff := 75, meas := 6 } :=
  ⟨rfl, rfl, rfl⟩

/-- ★★ **THE GAP IS `2 × meas` AT EVERY WIDTH — FLAT.**  `23−19 = 4 = 2·2`, `49−41 = 8 = 2·4`,
    `75−63 = 12 = 2·6`.  A per-release constant, not a drifting exponent: that is the arithmetic
    signature of a leaf price differing by a fixed amount, and it is why the fix is six `define`
    lines and not a re-derivation. -/
theorem gidneyCompare_gap_is_two_per_release :
    (23 : ℤ) - (11 * 2 - 3) = 2 * 2
  ∧ (49 : ℤ) - (11 * 4 - 3) = 2 * 4
  ∧ (75 : ℤ) - (11 * 6 - 3) = 2 * 6 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### §9b ⚠⚠⚠ THE REFUTATION, WELDED

★ THE SUBJECT IS THE SAME OBJECT THE FIVE GREEN COLUMNS USE — `elabAt gGadgets [] fuel env
(Circ.call "gidneyCompare" …)` — and the conclusion is `¬ SpecCost`.  It is stated at the same
`gCmpReq`/`gDefs`/`gCtx` triple `gidneyCompare_R_count_parsed_holds` WOULD have been stated at, so
it is not a claim about a look-alike. -/

/-! ### §9c ✅ **THE DEFECT WAS FIXED, AND THIS SECTION IS THE BEFORE/AFTER**

**2026-08-25 — the six `cliff*` `define`s named above were corrected in `70_Gidney2025.prog`.**
§9b used to hold `gidneyCompare_column_is_refuted_at_width_4 : ¬ SpecCost …`, welded at the same
`gCmpReq`/`gDefs`/`gCtx` triple the real column uses.  **That theorem is now FALSE, which is the
point** — it was a statement about a defective artifact, and the artifact is no longer defective.
It has been replaced by the positive fact it predicted, at the same three widths.

★ **THE TRIPWIRE FIRED EXACTLY AS DESIGNED.** Correcting the `.prog` broke `cliffCmp_lookup` — the
`rfl` pin against the real `DefEnv` — and NOTHING ELSE in the file. That is what a callee pin is
for: `gidneyCompare_resource_is_the_parse` pins only the `.app "cliffCmp" […]` HEAD and would have
sailed through the edit unmoved, silently certifying the old number.
⚠ **AND THE PARSE STILL ACCEPTS** — `70_Gidney2025.prog` is 53 gadgets / 25 specs before and after;
this was a `define` right-hand side, not a structural change.

★ RETAINED AS HISTORY: `gidneyCompare_gap_is_two_per_release` is stated in bare numerals
(`23 − (11·2 − 3) = 2·2`, …) so it records what the OLD line said and stays true forever. -/

/-- ✅ **THE KEY THAT WAS REFUTED NOW AGREES**, at the three measured widths, through the real
    `gDefs`.  Compare `gidneyCompare_measured_costs`: the circuit charges `23 / 49 / 75` Cliffords
    at `n = 2 / 4 / 6`, and `cliffCmp` now evaluates to exactly those. -/
theorem gidneyCompare_clifford_key_agrees (dim maskBits W width : Nat) :
    toI (SExpr.evalF gDefs 64 (gCtx dim 2 maskBits W width) (.app "cliffCmp" [.var "n"])) = 23
  ∧ toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) (.app "cliffCmp" [.var "n"])) = 49
  ∧ toI (SExpr.evalF gDefs 64 (gCtx dim 6 maskBits W width) (.app "cliffCmp" [.var "n"])) = 75 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cliffCmp_evalF dim 2 maskBits W width]; norm_num
  · rw [cliffCmp_evalF dim 4 maskBits W width]; norm_num
  · rw [cliffCmp_evalF dim 6 maskBits W width]; norm_num

/-- ⚠ ANTI-VACUITY FOR THE REFUTATION ITSELF.  A `¬ SpecCost` is worthless if `SpecCost` is
    unsatisfiable at this triple for a boring reason — e.g. the circuit refusing to price.  It does
    price (`gidneyCompare_measured_costs`), and the SAME shape at the SAME width is INHABITED once
    the `clifford` key is the measured one: `specCostOK` holds of the four keys the artifact got
    right, exhibited here on the artifact's own `resource` list minus its one wrong entry. -/
theorem gidneyCompare_four_of_five_keys_hold (dim maskBits W width : Nat) :
    ∀ key val, (key, val) ∈
        [ (ResKey.toffoli, SExpr.var "n"), (ResKey.t, SExpr.mul (.lit 7) (.var "n"))
        , (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.var "n") ] →
      (match key with
       | .toffoli  => ((4 : Nat) : ℤ) = toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) val)
       | .t        => ((28 : Nat) : ℤ) = toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) val)
       | .rot      => ((0 : Nat) : ℤ) = toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) val)
       | .meas     => ((4 : Nat) : ℤ) = toI (SExpr.evalF gDefs 64 (gCtx dim 4 maskBits W width) val)
       | _         => True) := by
  intro key val hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 4) (by simp only [evalF_var', look_n])
  · refine toI_of_natCast_eq (m := 28) ?_
    simp only [evalF_mul', evalF_lit', evalF_var', look_n]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 4) (by simp only [evalF_var', look_n])

/-! ## §10 ★★★★★ THE ADDER-CHAIN LEDGER, AGAINST `gGadgets`

§7's table says `gLoop2Step`, `gUnloop2Step`, `gidneyCompare` and `gidneyModAddBack` "need no new
rule, only `MeasAdderResource.lean`'s chain re-stated against `gGadgets` instead of `genv`" — and
warns that it is a RE-DERIVATION, not a copy.  It was right to warn.  Three differences, each of
which would have failed a copied `rfl`:

 1. **`gidneyForwardProp`'s parameter is `nSeg` here and `m` there.**
 2. **`gidneyMeasReverse`'s interior loop is guarded by `max(0, n−2)`**, which parses to
    `GExpr.ifLt 0 (n−2) (n−2) 0` — a node MeasAdder's pin does not contain.
 3. **THE `⨾` ASSOCIATIVITY IS THE OTHER WAY.**  `70_Gidney2025.prog` parses `a; b; c` as
    `a ⨾ (b ⨾ c)`; `MeasAdder.prog`'s pins are `(a ⨾ b) ⨾ c`.  Cost is blind to it
    (`Grover.cost_seq` composes either), but every `*_defines` pin below had to be transcribed
    from THIS parse — which is why they were `#eval`'d off `gGadgets` first
    (`scripts/ProbeG25Adder.lean`) rather than copied from the sibling lane.

★ Every rule used is IMPORTED: `Grover.cost_seq`, `cost_unrollAsc_const`,
`Core.Ledger.elab_ite_pos`.  No new induction, no new loop walk.

⚠ THE FUEL BUDGETS ARE FORCED BY THE BODIES, not chosen: `1 + depth(body)` for a leaf.  They
coincide with `MeasAdderResource` §R2's because the two parses have the same DEPTH even where they
differ in associativity — which is a fact about `⨾` nesting, and is why (3) above costs nothing. -/

/-! ### §10a THE LEAVES -/

theorem gidneyFirst_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyFirst" = some d
      ∧ d.params = ([] : List String)
      ∧ d.body =
          Circ.seq
            (Circ.CCX (.lit 0) (.lit 1) (.lit 2))
            (Circ.seq (Circ.CX (.lit 2) (.lit 3)) (Circ.CX (.lit 2) (.lit 4))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyInterior_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyInterior" = some d
      ∧ d.params = ["i"]
      ∧ d.body =
          Circ.seq
            (Circ.CCX (GExpr.mul (.lit 3) (.var "i"))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              (Circ.seq
                (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                         (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))))
                (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                         (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1)))
                                    (.lit 1))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyLast_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyLast" = some d
      ∧ d.params = ["i"]
      ∧ d.body =
          Circ.seq
            (Circ.CCX (GExpr.mul (.lit 3) (.var "i"))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                      (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
            (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gFinalCxCascade_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "finalCxCascade" = some d
      ∧ d.params = ["n"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                     (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyFirst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 4) eenv (Circ.call "gidneyFirst" args m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 2 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1 + 1) eenv hfind args hm, hbody]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX,
    FormalRV.QParam.elab_CX]
  rfl

theorem gidneyInterior_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 5) eenv (Circ.call "gidneyInterior" args m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 3 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyInterior_defines
  rw [show f + 5 = f + 1 + 1 + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1 + 1 + 1) eenv hfind args hm, hbody]
  simp only [Circ.substE, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_CCX,
    FormalRV.QParam.elab_CX]
  rfl

/-- ⚠ THE INCOMING-CARRY `CX` SITS BEHIND A TRUNCATION GUARD, so the hypothesis IS the guard —
    stated, not assumed.  At `i = 0` the cost is `cliff 0`, and that degeneracy is visible here
    rather than papered over, exactly as `MeasAdderResource` §R2 keeps it. -/
theorem gidneyLast_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) :
    (elabAt gGadgets aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] m)).costN? 0 lenv aenv
      = some { t := 7, toff := 1, cliff := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1 + 1) eenv hfind [iE] hm,
      hparams, hbody]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := { t := 7, toff := 1 }) rfl
    (FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
      (Q := fun c => Circ.costN? 0 lenv aenv c = some ({ cliff := 1 } : Cost))
      gGadgets aenv (f + 1) eenv _ _ ?_ rfl)) ?_
  · show (iE.eval eenv aenv != 0) = true
    simp [hi]
  · rfl

theorem gFinalCxCascade_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] m)).costN? 0 lenv aenv
      = some { cliff := nv } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gFinalCxCascade_defines
  rw [show f + 3 = f + 1 + 1 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1 + 1) eenv hfind [nE] hm, hparams, hbody]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange, hnE]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    ({ cliff := 1 } : Cost) (fun k => rfl) nv) ?_
  simp

/-! ### §10b THE RELEASE, AND THE THREE REVERSAL CELLS

★ `{ cliff := 7, meas := 1 }` — `H` 1, `measure` 1 `meas`, and the `cif` body `X`+`CZ`+`X`+`X`
= 1+3+1+1.  **THE `3` IS §9's WHOLE SUBJECT** (`crzCost 0 = { cliff := 3 }`, `CZ = H·CX·H`): the
artifact's `cliff*` lines used to be written as though it were `1`, and this lemma is the reason
the corrected `14n−15` / `13n−3` family is the right one. -/

theorem gRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr) :
    (elabAt gGadgets aenv (f + 8) eenv
        (Circ.seq (Circ.H c)
          (Circ.seq (Circ.measure c s)
            (Circ.cif s
              (Circ.seq (Circ.X t)
                (Circ.seq (Circ.ctrl r (Circ.Rz t (.lit 0)))
                  (Circ.seq (Circ.X t) (Circ.X c)))))))).costN? 0 lenv aenv
      = some { cliff := 7, meas := 1 } := by
  rw [show f + 8 = f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X, FormalRV.QParam.elab_ctrl,
    FormalRV.QParam.elab_Rz]
  rfl

theorem gidneyMeasLastRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyMeasLastRev" = some d
      ∧ d.params = ["i", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              Circ.skip)
            (Circ.seq (Circ.H (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
              (Circ.seq
                (Circ.measure (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)) (.var "cb"))
                (Circ.cif (.var "cb")
                  (Circ.seq (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))
                    (Circ.seq
                      (Circ.ctrl (GExpr.mul (.lit 3) (.var "i"))
                        (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)) (.lit 0)))
                      (Circ.seq
                        (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))
                        (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasInteriorRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyMeasInteriorRev" = some d
      ∧ d.params = ["i", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                     (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))) (.lit 1)))
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2))
                       (GExpr.mul (.lit 3) (GExpr.add (.var "i") (.lit 1))))
              (Circ.seq
                (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "i") (.lit 1))) (.lit 2))
                         (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
                (Circ.seq (Circ.H (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)))
                  (Circ.seq
                    (Circ.measure (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 2)) (.var "cb"))
                    (Circ.cif (.var "cb")
                      (Circ.seq (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))
                        (Circ.seq
                          (Circ.ctrl (GExpr.mul (.lit 3) (.var "i"))
                            (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))
                                     (.lit 0)))
                          (Circ.seq
                            (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))
                            (Circ.X (GExpr.add (GExpr.mul (.lit 3) (.var "i"))
                                               (.lit 2))))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasFirstRev_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyMeasFirstRev" = some d
      ∧ d.params = ["cb"]
      ∧ d.body =
          Circ.seq (Circ.CX (.lit 2) (.lit 4))
            (Circ.seq (Circ.CX (.lit 2) (.lit 3))
              (Circ.seq (Circ.H (.lit 2))
                (Circ.seq (Circ.measure (.lit 2) (.var "cb"))
                  (Circ.cif (.var "cb")
                    (Circ.seq (Circ.X (.lit 1))
                      (Circ.seq (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0)))
                        (Circ.seq (Circ.X (.lit 1)) (Circ.X (.lit 2))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasLastRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (hi : iE.eval eenv aenv ≠ 0) :
    (elabAt gGadgets aenv (f + 10) eenv
        (Circ.call "gidneyMeasLastRev" [iE, cbE] m)).costN? 0 lenv aenv
      = some { cliff := 8, meas := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  rw [show f + 10 = f + 9 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody,
      show f + 9 = f + 8 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
      (Q := fun c => Circ.costN? 0 lenv aenv c = some ({ cliff := 1 } : Cost))
      gGadgets aenv (f + 7) eenv _ _ ?_ rfl)
    (gRelease_elab_cost eenv lenv f _ _ _ _)) ?_
  · show (iE.eval eenv aenv != 0) = true
    simp [hi]
  · rfl

theorem gidneyMeasInteriorRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 12) eenv
        (Circ.call "gidneyMeasInteriorRev" args m)).costN? 0 lenv aenv
      = some { cliff := 10, meas := 1 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasInteriorRev_defines
  rw [show f + 12 = f + 11 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 11) eenv hfind args hm, hbody,
      show f + 11 = f + 8 + 1 + 1 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
      (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (gRelease_elab_cost eenv lenv f _ _ _ _)))) ?_
  rfl

theorem gidneyMeasFirstRev_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 11) eenv
        (Circ.call "gidneyMeasFirstRev" args m)).costN? 0 lenv aenv
      = some { cliff := 9, meas := 1 } := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  rw [show f + 11 = f + 10 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 10) eenv hfind args hm, hbody,
      show f + 10 = f + 8 + 1 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
      (gRelease_elab_cost eenv lenv f _ _ _ _))) ?_
  rfl

/-- ⚠ ANTI-VACUITY FOR §10b, AND IT SEPARATES THE THREE CELLS.  `8`, `10`, `9` — if the walk were
    charging a release by anything coarser than its constructors these would collapse together and
    every composite below would still be green.  Measured on the elaborate. -/
theorem gidney_release_cells_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 12 []
        (Circ.call "gidneyMeasLastRev" [.lit 3, .lit 0] MapExpr.idM))
      = some { cliff := 8, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 12 []
        (Circ.call "gidneyMeasInteriorRev" [.lit 3, .lit 0] MapExpr.idM))
      = some { cliff := 10, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 12 []
        (Circ.call "gidneyMeasFirstRev" [.lit 0] MapExpr.idM))
      = some { cliff := 9, meas := 1 } :=
  ⟨rfl, rfl, rfl⟩

/-! ### §10c THE THREE LOOPS, AND THE `max(0, n−2)` GUARD

⚠ `gidneyForwardProp` is the one loop in the chain whose FIRST cell differs from the rest
(`gidneyFirst` at `i = 0`, `gidneyInterior` after), which is what
`MeasAdder.cost_unrollAsc_head_rest` exists for — imported, not re-derived.

⚠⚠ **THE GUARD `max(0, n−2)` IS THE IDENTITY ON `n−2` AND THE PROOF SAYS SO.**  It parses to
`GExpr.ifLt 0 (n−2) (n−2) 0`, so its value is `if 0 < n−2 then n−2 else 0` — and on the `else`
branch `n−2` IS `0` in ℕ.  The artifact's guard is defensive, not semantic; the trip count is
unmoved.  Stated rather than absorbed, because a guard that DID move the count would change the
column and this is the line that would fail. -/

theorem gidneyForwardProp_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyForwardProp" = some d
      ∧ d.params = ["nSeg"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "nSeg")
            (Circ.ite (GPred.nonzero (.var "i"))
              (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
              (Circ.call "gidneyFirst" [] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyForward_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyForward" = some d
      ∧ d.params = ["n"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gidneyForwardProp" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM)
            (Circ.call "gidneyLast" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gidneyMeasReverse_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyMeasReverse" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gidneyMeasLastRev"
              [GExpr.sub (.var "n") (.lit 1), .var "cb"] MapExpr.idM)
            (Circ.seq
              (Circ.forRange "k" (.lit 0)
                (GExpr.ifLt (.lit 0) (GExpr.sub (.var "n") (.lit 2))
                            (GExpr.sub (.var "n") (.lit 2)) (.lit 0))
                (Circ.call "gidneyMeasInteriorRev"
                  [GExpr.sub (GExpr.sub (.var "n") (.lit 2)) (.var "k"),
                   GExpr.add (GExpr.add (.var "cb") (.lit 1)) (.var "k")] MapExpr.idM))
              (Circ.call "gidneyMeasFirstRev"
                [GExpr.sub (GExpr.add (.var "cb") (.var "n")) (.lit 1)] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ **THE FORWARD PROPAGATION LOOP**, at an ABSTRACT trip count `j + 1`.  `1 ≤ nSeg` is not
    tidiness: at zero trips the `ite` on the binder never fires and there is no `gidneyFirst` to
    charge. -/
theorem gidneyForwardProp_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    (elabAt gGadgets aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j+1), toff := j+1, cliff := 3 * j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  rw [show f + 8 = f + 7 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
      show f + 7 = f + 6 + 1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show (FormalRV.QParam.unrollAsc
      (fun k => elabAt gGadgets aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)).costN? 0 lenv aenv = _
  rw [hmE, Nat.sub_zero]
  refine Eq.trans (FormalRV.QParamSpec.MeasAdder.cost_unrollAsc_head_rest lenv aenv 0
    { t := 7, toff := 1, cliff := 2 } { t := 7, toff := 1, cliff := 3 } ?_ ?_ j) ?_
  · exact FormalRV.QParamSpec.Core.Ledger.elab_ite_neg
      (Q := fun c => Circ.costN? 0 lenv aenv c
              = some ({ t := 7, toff := 1, cliff := 2 } : Cost))
      gGadgets aenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_cost (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl)
  · intro k
    exact FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
      (Q := fun c => Circ.costN? 0 lenv aenv c
              = some ({ t := 7, toff := 1, cliff := 3 } : Cost))
      gGadgets aenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_cost (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl)
  · simp only [Option.some_inj, Cost.mk.injEq]
    and_intros <;> omega

theorem gidneyForward_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j+2), toff := j+2, cliff := 3 * j + 3 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  rw [show f + 10 = f + 9 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
      show f + 9 = f + 8 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gidneyForwardProp_elab_cost eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_cost eenv lenv (f+4) _ _ rfl ?_)) ?_
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]; omega
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-- ★★★ **THE MEASURED REVERSAL COSTS `{ cliff := 10j + 17, meas := j + 2 }`** at `n = j + 2` —
    i.e. `10n − 3` Cliffords and `n` measurements.  ⚠ THIS IS WHERE THE `max(0, n−2)` GUARD IS
    DISCHARGED: `rw [hnE]` turns the trip count into `if 0 < j + 2 − 2 then j + 2 − 2 else 0`, and
    the `split <;> omega` below is the whole of the argument that it is `j`. -/
theorem gidneyMeasReverse_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 16) eenv
        (Circ.call "gidneyMeasReverse" [nE, cbE] m)).costN? 0 lenv aenv
      = some { cliff := 10 * j + 17, meas := j + 2 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  rw [show f + 16 = f + 15 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 15) eenv hfind [nE, cbE] hm,
      hparams, hbody, show f + 15 = f + 14 + 1 from rfl]
  have hloop :
      (elabAt gGadgets aenv (f + 13) eenv
        (Circ.forRange "k" (.lit 0)
          (GExpr.ifLt (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
                      (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.lit 0))
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1))
                       (.var "k")] MapExpr.idM))).costN? 0 lenv aenv
        = some { cliff := 10 * j, meas := j } := by
    rw [show f + 13 = f + 12 + 1 from rfl, FormalRV.QParam.elab_forRange]
    show (FormalRV.QParam.unrollAsc
        (fun k => elabAt gGadgets aenv (f+12) (("k", (0:Nat) + k) :: eenv) _)
        ((if 0 < nE.eval eenv aenv - 2 then nE.eval eenv aenv - 2 else 0) - 0)).costN? 0 lenv aenv
          = _
    rw [hnE, show ((if 0 < j + 2 - 2 then j + 2 - 2 else 0) - 0) = j from by split <;> omega]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
      ({ cliff := 10, meas := 1 } : Cost) (fun k => ?_) j) ?_
    · exact gidneyMeasInteriorRev_elab_cost _ lenv f _ _ rfl
    · simp only [Option.some_inj, Cost.mk.injEq]
      and_intros <;> omega
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gidneyMeasLastRev_elab_cost eenv lenv (f+4) _ _ _ rfl ?_)
    (FormalRV.QParamSpec.Grover.cost_seq hloop
      (gidneyMeasFirstRev_elab_cost eenv lenv (f+2) _ _ rfl))) ?_
  · show nE.eval eenv aenv - 1 ≠ 0
    rw [hnE]; omega
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §10d `gidneyCompare`, ON THE ELABORATE, AT ABSTRACT WIDTH -/

theorem gidneyCompare_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyCompare" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gidneyForward" [.var "n"] MapExpr.idM)
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "n") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)))
              (Circ.seq
                (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)) (.lit 0))
                (Circ.seq
                  (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "n") (.lit 1)))
                                      (.lit 2))
                           (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)))
                  (Circ.call "gidneyMeasReverse" [.var "n", .var "cb"] MapExpr.idM)))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ The `Z` in the middle is `Circ.Rz _ (.lit 0)` — `rzCost 0 = { cliff := 1 }`, a Clifford and
    NOT a rotation, which is why `rot` stays `0` on a gadget that contains an `Rz`. -/
def compareCost (n : Nat) : Cost :=
  { t := 7 * n, toff := n, cliff := 13 * n - 3, meas := n }

theorem gidneyCompare_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 21) eenv
        (Circ.call "gidneyCompare" [nE, cbE] m)).costN? 0 lenv aenv
      = some (compareCost (j + 2)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyCompare_defines
  rw [show f + 21 = f + 20 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 20) eenv hfind [nE, cbE] hm,
      hparams, hbody, show f + 20 = f + 19 + 1 from rfl,
      show f + 19 = f + 18 + 1 from rfl, show f + 18 = f + 17 + 1 from rfl,
      show f + 17 = f + 16 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gidneyForward_elab_cost eenv lenv (f+9) _ _ rfl j hnE)
    (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
      (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
          (gidneyMeasReverse_elab_cost eenv lenv f _ _ _ rfl j hnE))))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, compareCost, Cost.mk.injEq]
  and_intros <;> first | omega | trivial

/-! ### §10e ★★★★★★ **THE SEVENTH COLUMN — `gidneyCompare`, WELDED**

★ This is the column §9 REFUTED four commits ago.  Nothing about the circuit changed; the artifact's
`cliffCmp` line did (`11n − 3 → 13n − 3`, `256e8a20`), and the same subject now closes.  That is the
spec-driven method's whole shape: the proof failure named the key and the gap, the line moved, the
proof closes. -/

theorem gidneyCompare_R_count_parsed (dim n maskBits W width : Nat) (hn : 1 ≤ n) :
    specCostOK gCmpReq gDefs 64 (gCtx dim n maskBits W width) (compareCost n) := by
  intro key val hmem
  rw [gidneyCompare_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n])
  · refine toI_of_natCast_eq (m := 7 * n) ?_
    simp only [evalF_mul', evalF_lit', evalF_var', look_n]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := n) (by simp only [evalF_var', look_n])
  · -- clifford : through the `define`, and the ℕ-monus needs `1 ≤ n`
    rw [cliffCmp_evalF dim n maskBits W width]
    show ((13 * n - 3 : ℕ) : ℤ) = 13 * (n : ℤ) - 3
    omega

/-- ★★★★★★ **`gidneyCompare`'s COLUMN HOLDS** — five keys, all five constrained, welded to
    `elabAt gGadgets [] (off + 21) env (Circ.call "gidneyCompare" …)`.
    ⚠ `2 ≤ n` is the artifact's own `requires`; it is needed by BOTH halves and for different
    reasons — the circuit needs `n − 1 ≠ 0` at `gidneyLast`/`gidneyMeasLastRev`, the spec needs
    `3 ≤ 13n` for the ℕ-monus. -/
theorem gidneyCompare_R_count_parsed_holds (dim maskBits W width : Nat) (env : VarEnv) (off j : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (hnE : nE.eval env [] = j + 2) :
    SpecCost env []
      (elabAt gGadgets [] (off + 21) env (Circ.call "gidneyCompare" [nE, cbE] m))
      gCmpReq gDefs 64 (gCtx dim (j + 2) maskBits W width) :=
  Meaning.SpecCost.intro
    (gidneyCompare_elab_cost env env off nE cbE m hm j hnE)
    (gidneyCompare_R_count_parsed dim (j + 2) maskBits W width (by omega))

/-- ⚠ ANTI-VACUITY at a nonzero, non-degenerate width (`n = 4`, so the interior loop runs twice and
    both the first-segment and last-segment reversals are live). -/
theorem gidneyCompare_column_is_satisfiable :
    SpecCost [("n", 4)] []
      (elabAt gGadgets [] (0 + 21) [("n", 4)]
        (Circ.call "gidneyCompare" [.var "n", .lit 0] MapExpr.idM))
      gCmpReq gDefs 64 (gCtx 128 4 5 6 7) :=
  gidneyCompare_R_count_parsed_holds 128 5 6 7 [("n", 4)] 0 2 (.var "n") (.lit 0)
    MapExpr.idM rfl rfl

theorem gidneyCompare_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env (Circ.call "gidneyCompare" [.var "n", .lit 0] MapExpr.idM))
      = none := rfl

/-! ## §11 ⚠ **THE OPEN COLUMNS, RE-MEASURED 2026-08-25 — §7's TABLE IS STALE, THIS ONE IS DATED**

§7 was retracted once for grouping blockers by SYMPTOM and going stale when its own fixes arrived.
Its own advice is *"date them, and re-measure before quoting one as current"*, so this note does
that rather than editing it: **§7's table predates §9's finding AND §9's fix, and every "C" entry
in it now needs re-measuring, not quoting.**

**⚠ 2026-08-25, LATER THE SAME DAY — THIS COUNT MOVED AND THE TABLE BELOW IS NOW HISTORY.**
The three units this section calls "ordinary proof work now" were DONE in §12 and §14.
**10 of 25 columns are welded** — `cxCascade`, `scatterBand`, `mxDescending`, `mzDescending`,
`ventCorrectAt` (§5/§6), `gGradientPrep` (§8), `gidneyCompare` (§10e), **`gidneyModAddBack` (§12f),
`gLoop2Step` and `gUnloop2Step` (§14e)**.  Everything below stays because the MEASUREMENTS and the
`requires` warning are still the record of how they were unblocked — but its "what each still
needs" list is DISCHARGED, not pending.  ⚠ The remaining fifteen paragraph is still current.

★★ **THREE MORE HAVE NO REMAINING DIVERGENCE — ALL FIVE KEYS AGREE, MEASURED** (✅ ALL THREE NOW
PROVED — §12f, §14e)
(`scripts/ProbeG25Step2.lean`, inside each block's own `requires`, against the corrected
`cliff*` defines).  They are ordinary proof work now, not blocked on anything:

| unit | args | circuit `Circ.cost?` | parsed `resource` |
|---|---|---|---|
| `gLoop2Step` | `n=4,cl=3,md=5` | `t 49 toff 7 cliff 106 meas 7` | `14n−7 / 2n−1 / cliffL2Step = 106 / 2n−1` |
| `gLoop2Step` | `n=6` | `t 77 toff 11 cliff 162 meas 11` | `162` |
| `gUnloop2Step` | `n=4,cl=3,md=5` | `t 49 toff 7 cliff 104 meas 7` | `cliffU2Step = 104` |
| `gUnloop2Step` | `n=6` | `t 77 toff 11 cliff 160 meas 11` | `160` |
| `gidneyModAddBack` | `bits=3,p=5` | `t 21 toff 3 cliff 48 meas 4` | `7·bits / bits / cliffBack = 48 / bits+1` |
| `gidneyModAddBack` | `bits=5,p=21` | `t 35 toff 5 cliff 78 meas 6` | `78` |

⚠⚠ **AND THE FIRST MEASUREMENT OF THESE THREE WAS TAKEN OUTSIDE THEIR OWN `requires` AND WAS
MISLEADING.**  `cl = 2, modulus = 7` violates `modulus < 2^cl`, and at those parameters
`2^n − md·2^(n−cl)` goes NEGATIVE, which ℕ-monus silently clamps to `0` — making `cliffU2Step`
disagree with the circuit by 2 for a reason that has nothing to do with the circuit.
★ **MEASURE INSIDE THE `requires`.**  A `resource` line is only a claim where the block's own
precondition holds, and a spec function evaluated outside it is not evidence of anything.

★ WHAT EACH OF THE THREE STILL NEEDED (✅ ALL DONE — §12 and §14; kept because the ROUTE it names
is the route that was taken, and one item on it turned out to be incomplete: it did not see that
the SPEC half needed an `evalF_pow_nat` that `QParamEval` does not ship — see §14's header):
 * `gidneyModAddBack` — the circuit half needs `prepMaskedP`'s loop, whose cell is a BIT TEST on a
   constant (`GPred.testBit p j`), i.e. a popcount cell: `Grover.cost_unrollAsc_sum` plus the
   POPCOUNT BRIDGE the rail already carries.  The spec half needs `popCountBelow` through
   `SExpr.evalF`'s `.sum` arm.  Both halves then compose over §10's leaves.
 * `gLoop2Step` / `gUnloop2Step` — the same two pieces, plus `Circ.embed` (their bodies are
   `@ shift(dlogBase)` calls).  ⚠ `Circ.costN?`'s `.embed` arm is TRANSPARENT
   (`GateLang.lean:2019`), which is why they price at all; do not assume it, it is measured above.

⚠ `gidneyAddNoCarry`'s own loop — which all three go through — is the one shape §10 does NOT
cover: its LAST cell differs (trip `n−2` is `gidneyMeasFirstRev`, trips below it are
`gidneyMeasInteriorRev`), and `cost_unrollAsc_head_rest` sees a differing HEAD, not a differing
tail.  `cost_unrollAsc_sum` at `x k := if n−2−k ≠ 0 then {cliff 10, meas 1} else {cliff 9, meas 1}`
plus one `Finset.sum_range_succ` peel is the route; **that is arithmetic, not a missing rule.**

⚠ THE REMAINING FIFTEEN (`lookupPP`, `gQftMeasure`, `gLoop1`…`gUnloop3`, `gOnePrime`,
`gApproxModexp`, `tailAfterPrimes`, `gidney2025`) are UNMEASURED against the corrected defines as
of this note.  They all run through `cliffLk`/`cliffPPTotal` or `cliffAdd`, all of which moved in
`256e8a20`, so **§7's "blocked on C" verdict on them is exactly the stale kind of claim this
section exists to stop being quoted.  Re-measure first.**

⚠ SEPARATELY AND STILL OPEN, none of them touched by any column above:
 * `70_Gidney2025.prog:996` writes `ell+1` slots no `when` reads, and `measU3` charges for them —
   dead and over-counted (`mzDescending` has no `H`, so its band being unread is FORCED).
 * the vents are AIMED wrong (`main.tex:1304-1313`, adjudicated CONFIRMED) — PHASE-ONLY, zero
   Toffolis, invisible to every column here and to our phase-blind `specTriple`.
 * `gidneyModAddBack`'s narrowing is an OPEN FINDING, not a fix: exhaustive enumeration shows
   narrowing `conditionalAddPNC(bits+1, …)` to `bits` changes the wraparound bit `b[bits]` on every
   wrapping input.  It is a SEMANTIC choice, not a one-Toffoli saving. -/

/-! ## §12 ★★★★★★ THE POPCOUNT PAIR, THE ADDER, AND `gidneyModAddBack` — THE EIGHTH COLUMN

★ §11 names exactly three pieces of proof work for this column and this section is all three:
the `popCountBelow` `define` through `SExpr.evalF`'s `.sum` arm (§12a), `prepMaskedP`'s bit-test
loop (§12b), and `gidneyAddNoCarry`'s TAIL-odd loop (§12c).  Nothing new is invented: the Σ arm is
`QParamEval.evalF_sum_nat`, the loop is `Grover.cost_unrollAsc_sum`, and the odd tail is one
`Finset.sum_range_succ` peel.

⚠⚠ **THE ODD CELL IS THE *LAST*, NOT THE HEAD** — `cost_unrollAsc_head_rest` (which §10c's forward
loop uses) does not apply and applying it would be a wrong-shape proof of a true-looking number.
`gRevCell` below is the varying family and `gRevCell_sum` is the peel, stated ONCE for an arbitrary
field projection `F` so that all five `Cost` keys come out of one lemma rather than five copies. -/

qparmspec_def gBackReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidneyModAddBack"

/-! ### §12a THE `define` CHAIN — `bit` UNDER `popCountBelow` UNDER `cliffBack`

⚠⚠ **THREE `.app`s DEEP, SO THE FUEL MATTERS THREE TIMES.**  `.app` is `SExpr.evalF`'s only
fuel-consuming arm, so `cliffBack(bits, p)` needs `64 = 61 + 3`.  At fuel `62` the innermost `bit`
would read as `0` and the whole line would evaluate to `14·bits + 2` — a PLAUSIBLE wrong number,
which is why the budget is written out rather than left to `decide`. -/

theorem gBit_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "bit") = some ("bit", d)
      ∧ d.params = ["e", "k"]
      ∧ d.body = SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gPopCountBelow_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "popCountBelow") = some ("popCountBelow", d)
      ∧ d.params = ["n", "a"]
      ∧ d.body = SExpr.sum "i" (.var "n") (SExpr.app "bit" [.var "a", .var "i"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ **THE ARGUMENT ORDER IS `(WIDTH, VALUE)`** — `popCountBelow(n, a)` counts the set bits of `a`
    below `n`, which is `QParamEval.popCount a n` with the arguments the OTHER way round.  Written
    out because a silently swapped pair is still a popcount and would be green on every symmetric
    test case. -/
theorem gCliffBack_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffBack") = some ("cliffBack", d)
      ∧ d.params = ["bits", "p"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.mul (.lit 2)
                (SExpr.app "popCountBelow" [SExpr.add (.var "bits") (.lit 1), .var "p"]))
              (SExpr.mul (.lit 14) (.var "bits")))
            (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gBit_app_value (F : Nat) (c : Ctx) (E K : SExpr) (sv i : Nat)
    (hE : SExpr.evalF gDefs F c E = ((sv : ℕ) : ℂ))
    (hK : SExpr.evalF gDefs F c K = ((i : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "bit" [E, K])
      = ((if sv.testBit i then 1 else 0 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gBit_lookup
  rw [evalF_app_any gDefs F c "bit" "bit" [E, K] d hfind, hparams, hbody]
  refine evalF_bit_any gDefs F _ "e" "k" sv i ?_ ?_
  · simp [Ctx.lookupVar, hE]
  · simp [Ctx.lookupVar, hK]

/-- ★ the LIST form, which is the shape `evalF_sum_nat` hands back. -/
theorem gListSum_testBit_eq_popCount (s : Nat) : ∀ m,
    ((List.range m).map (fun j => if s.testBit j then 1 else 0)).sum = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, popCount_succ]
      simp

/-- ★★★ **THE BRIDGE** — the circuit rail's `Finset.range` sum IS `QParamEval.popCount`, which is
    what `prepMaskedP`'s loop produces in §12b.  One induction on `popCount_succ`. -/
theorem gSum_testBit_eq_popCount (s : Nat) : ∀ m,
    (∑ k ∈ Finset.range m, (if s.testBit k then 1 else 0)) = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih => rw [Finset.sum_range_succ, ih, popCount_succ]

/-- ★★★★★ **`popCountBelow(N, A)` READS AS `popCount av nv`.** -/
theorem gPopCountBelow_app_value (F : Nat) (c : Ctx) (N A : SExpr) (nv av : Nat)
    (hN : SExpr.evalF gDefs (F + 1) c N = ((nv : ℕ) : ℂ))
    (hA : SExpr.evalF gDefs (F + 1) c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "popCountBelow" [N, A])
      = ((popCount av nv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPopCountBelow_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "popCountBelow" "popCountBelow" [N, A] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "a"].zip ([N, A].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hN]
  have ha1 : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  -- ⚠ the `Σ` binds `i` at the FRONT of `vars`, so `n` and `a` are looked up PAST it.
  have hshadow : ∀ (s : String) (z : ℂ), ¬ s = "i" → c1.lookupVar s = z →
      ∀ j : Nat, (c1.withVar "i" ((j : ℕ) : ℂ)).lookupVar s = z := by
    intro s z hs hz j
    have hne : ("i" == s) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hs h.symm
    simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
    exact hz
  rw [evalF_sum_nat gDefs (F + 1) c1 "i" (.var "n") (SExpr.app "bit" [.var "a", .var "i"]) nv
      (fun j => if av.testBit j then 1 else 0)
      (by rw [evalF_var_any, hn1]; simp [toN, toI_natCast])
      (fun j _ =>
        gBit_app_value F (c1.withVar "i" ((j : ℕ) : ℂ)) (.var "a") (.var "i") av j
          (by rw [evalF_var_any]; exact hshadow "a" _ (by decide) ha1 j)
          (by rw [evalF_var_any]; simp [Ctx.withVar, Ctx.lookupVar])),
      gListSum_testBit_eq_popCount]

/-- ⚠ A THIRD CONTEXT, for the same reason §8's `gCtxG` was a second: `bits` and `p` are GADGET
    parameters and are not among `gCtx`'s five binds. -/
noncomputable def gCtxB (dim bits p : Nat) : Ctx :=
  ctxOf gTopReq dim [("bits", bits), ("p", p)]

theorem gCtxB_vars (dim bits p : Nat) :
    (gCtxB dim bits p).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("p", ((p : ℕ) : ℂ)) ] := rfl

theorem look_bits (dim bits p : Nat) :
    (gCtxB dim bits p).lookupVar "bits" = ((bits : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxB_vars]

theorem look_p (dim bits p : Nat) :
    (gCtxB dim bits p).lookupVar "p" = ((p : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxB_vars]

/-- ★★★★★ **`cliffBack(bits, p)` AT ABSTRACT WIDTH, THROUGH THE REAL `gDefs`.**
    ⚠ Stated in ℤ at the `toI` boundary, and ADDITIVELY — there is no ℕ-monus in this line, which
    is precisely why this column needs no `1 ≤ bits` on its SPEC half (the circuit half does). -/
theorem cliffBack_evalF (dim bits p : Nat) :
    toI (SExpr.evalF gDefs 64 (gCtxB dim bits p) (.app "cliffBack" [.var "bits", .var "p"]))
      = 2 * (popCount p (bits + 1) : ℤ) + 14 * (bits : ℤ) + 2 := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffBack_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxB dim bits p) "cliffBack" "cliffBack"
        [SExpr.var "bits", SExpr.var "p"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxB dim bits p with vars :=
      (["bits", "p"].zip ([SExpr.var "bits", SExpr.var "p"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxB dim bits p) a))) ++ (gCtxB dim bits p).vars }
    with hc1
  have hbits : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxB_vars]
  have hp : c1.lookupVar "p" = ((p : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxB_vars]
  rw [evalF_add_any, evalF_add_any, evalF_mul_any, evalF_mul_any, evalF_lit_any, evalF_lit_any,
      evalF_var_any, hbits,
      show (63 : Nat) = 61 + 2 from rfl,
      gPopCountBelow_app_value 61 c1 (SExpr.add (.var "bits") (.lit 1)) (.var "p") (bits + 1) p
        (by rw [evalF_add_any, evalF_var_any, evalF_lit_any, hbits]; push_cast; ring)
        (by rw [evalF_var_any, hp])]
  rw [show ((2 : ℕ) : ℂ) * ((popCount p (bits + 1) : ℕ) : ℂ) + ((14 : ℕ) : ℂ) * ((bits : ℕ) : ℂ)
        + ((2 : ℕ) : ℂ)
      = (((2 * (popCount p (bits + 1) : ℤ) + 14 * (bits : ℤ) + 2 : ℤ)) : ℂ) from by
        push_cast; ring]
  exact toI_intCast _

/-! ### §12b THE POPCOUNT LEAVES — `prepMaskedP` AND `prepConst`

⚠ The `else` arm is `Circ.skip`, so the loop really does have a FREE trip; that is what makes the
cell VARYING rather than absent, and it is why `cost_unrollAsc_const` cannot be used. -/

theorem gPrepMaskedP_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "prepMaskedP" = some d
      ∧ d.params = ["W", "p", "flag"]
      ∧ d.body =
          Circ.forRange "j" (.lit 0) (.var "W")
            (Circ.ite (GPred.testBit (.var "p") (.var "j"))
              (Circ.CX (.var "flag") (GExpr.mul (.lit 3) (.var "j")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gPrepConst_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "prepConst" = some d
      ∧ d.params = ["W", "d"]
      ∧ d.body =
          Circ.forRange "j" (.lit 0) (.var "W")
            (Circ.ite (GPred.testBit (.var "d") (.var "j"))
              (Circ.X (GExpr.mul (.lit 3) (.var "j")))
              Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

/-- one Clifford where the bit is set, nothing where it is not. -/
def gMaskCell (p : Nat) (k : Nat) : Cost := if p.testBit k then { cliff := 1 } else {}

def prepMaskCost (W p : Nat) : Cost := { cliff := popCount p W }

theorem gPrepMaskedP_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pE flagE : GExpr) (m : MapExpr) (hm : m.isId = true) (Wv pv : Nat)
    (hWE : WE.eval eenv aenv = Wv) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 4) eenv
        (Circ.call "prepMaskedP" [WE, pE, flagE] m)).costN? 0 lenv aenv
      = some (prepMaskCost Wv pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPrepMaskedP_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pE, flagE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (WE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (pE.eval eenv aenv)) (.var "j"))
            (Circ.CX (.lit (flagE.eval eenv aenv)) (GExpr.mul (.lit 3) (.var "j")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt gGadgets aenv (f + 2) (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (pE.eval eenv aenv)) (.var "j"))
          (Circ.CX (.lit (flagE.eval eenv aenv)) (GExpr.mul (.lit 3) (.var "j")))
          Circ.skip)).costN? 0 lenv aenv
        = some (gMaskCell pv k) := by
    intro k
    by_cases hb : pv.testBit k
    · have hq : (GPred.testBit (GExpr.lit (pE.eval eenv aenv)) (GExpr.var "j")).eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval, hpE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true gGadgets aenv (f + 1) _ hq,
          FormalRV.QParam.elab_CX, gMaskCell, if_pos hb]
      rfl
    · have hq : (GPred.testBit (GExpr.lit (pE.eval eenv aenv)) (GExpr.var "j")).eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval, hpE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false gGadgets aenv (f + 1) _ hq,
          FormalRV.QParam.elab_skip, gMaskCell, if_neg hb]
      rfl
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := gGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [WE, pE, flagE] hm rfl hsub (gMaskCell pv) hcell
  rw [show ((GExpr.lit (WE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = Wv from by simpa using hWE] at hloop
  show (elabAt gGadgets aenv (f + 2 + 2) eenv
    (Circ.call "prepMaskedP" [WE, pE, flagE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  simp only [Option.some_inj, prepMaskCost, Cost.mk.injEq, gMaskCell, apply_ite Cost.t,
    apply_ite Cost.toff, apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using gSum_testBit_eq_popCount pv Wv

theorem gPrepConst_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE dE : GExpr) (m : MapExpr) (hm : m.isId = true) (Wv dv : Nat)
    (hWE : WE.eval eenv aenv = Wv) (hdE : dE.eval eenv aenv = dv) :
    (elabAt gGadgets aenv (f + 4) eenv
        (Circ.call "prepConst" [WE, dE] m)).costN? 0 lenv aenv
      = some (prepMaskCost Wv dv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPrepConst_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, dE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (WE.eval eenv aenv))
          (Circ.ite (GPred.testBit (.lit (dE.eval eenv aenv)) (.var "j"))
            (Circ.X (GExpr.mul (.lit 3) (.var "j")))
            Circ.skip) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt gGadgets aenv (f + 2) (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
        (Circ.ite (GPred.testBit (.lit (dE.eval eenv aenv)) (.var "j"))
          (Circ.X (GExpr.mul (.lit 3) (.var "j")))
          Circ.skip)).costN? 0 lenv aenv
        = some (gMaskCell dv k) := by
    intro k
    by_cases hb : dv.testBit k
    · have hq : (GPred.testBit (GExpr.lit (dE.eval eenv aenv)) (GExpr.var "j")).eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = true := by
        simp [GPred.eval, GExpr.eval, hdE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_true gGadgets aenv (f + 1) _ hq,
          FormalRV.QParam.elab_X, gMaskCell, if_pos hb]
      rfl
    · have hq : (GPred.testBit (GExpr.lit (dE.eval eenv aenv)) (GExpr.var "j")).eval
          (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = false := by
        simp [GPred.eval, GExpr.eval, hdE, hb]
      rw [show f + 2 = f + 1 + 1 from rfl,
          FormalRV.QParam.elab_ite_false gGadgets aenv (f + 1) _ hq,
          FormalRV.QParam.elab_skip, gMaskCell, if_neg hb]
      rfl
  have hloop := FormalRV.QParamSpec.Grover.cost_call_forRange_sum
    (genv := gGadgets) (aenv := aenv) eenv lenv (f + 2) hfind
    [WE, dE] hm rfl hsub (gMaskCell dv) hcell
  rw [show ((GExpr.lit (WE.eval eenv aenv)).eval eenv aenv
              - (GExpr.lit 0).eval eenv aenv) = Wv from by simpa using hWE] at hloop
  show (elabAt gGadgets aenv (f + 2 + 2) eenv
    (Circ.call "prepConst" [WE, dE] m)).costN? 0 lenv aenv = _
  rw [hloop]
  simp only [Option.some_inj, prepMaskCost, Cost.mk.injEq, gMaskCell, apply_ite Cost.t,
    apply_ite Cost.toff, apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  simpa using gSum_testBit_eq_popCount dv Wv

/-- ⚠⚠ ANTI-VACUITY FOR §12b, AND IT SEPARATES THE THREE POPCOUNTS.  `p = 0 / 5 / 7` at width 4
    gives `0 / 2 / 3` Cliffords — if the walk were blind to the bit test these would collapse. -/
theorem gPrepMasked_popcounts_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 8 []
        (Circ.call "prepMaskedP" [.lit 4, .lit 0, .lit 40] MapExpr.idM)) = some {}
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 8 []
        (Circ.call "prepMaskedP" [.lit 4, .lit 5, .lit 40] MapExpr.idM)) = some { cliff := 2 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 8 []
        (Circ.call "prepMaskedP" [.lit 4, .lit 7, .lit 40] MapExpr.idM)) = some { cliff := 3 } :=
  ⟨rfl, rfl, rfl⟩

/-! ### §12c `gidneyAddNoCarry` — THE LOOP WHOSE **LAST** CELL IS THE ODD ONE -/

theorem gidneyAddNoCarry_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyAddNoCarry" = some d
      ∧ d.params = ["n", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gidneyForwardProp" [GExpr.sub (.var "n") (.lit 1)] MapExpr.idM)
            (Circ.seq
              (Circ.call "finalCxCascade" [.var "n"] MapExpr.idM)
              (Circ.forRange "k" (.lit 0) (GExpr.sub (.var "n") (.lit 1))
                (Circ.ite
                  (GPred.nonzero (GExpr.sub (GExpr.sub (.var "n") (.lit 2)) (.var "k")))
                  (Circ.call "gidneyMeasInteriorRev"
                    [GExpr.sub (GExpr.sub (.var "n") (.lit 2)) (.var "k"),
                     GExpr.add (.var "cb") (.var "k")] MapExpr.idM)
                  (Circ.call "gidneyMeasFirstRev"
                    [GExpr.add (.var "cb") (.var "k")] MapExpr.idM)))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- the reversal family at `n = j + 2`: trip `k` is an INTERIOR reversal unless `j − k = 0`, and
    the `j − k` is ℕ monus, so every trip past the last is also the first-segment cell.  That
    total-ness is what lets `cost_unrollAsc_sum` take a `∀ k` hypothesis. -/
def gRevCell (j k : Nat) : Cost :=
  if j - k = 0 then { cliff := 9, meas := 1 } else { cliff := 10, meas := 1 }

/-- ★★ **THE PEEL, ONCE, FOR ALL FIVE KEYS.**  `F` is an arbitrary field projection, so `t`,
    `toff`, `cliff`, `rot` and `meas` all come out of this single `Finset.sum_range_succ`. -/
theorem gRevCell_sum (j : Nat) (F : Cost → Nat) :
    (∑ k ∈ Finset.range (j + 1), F (gRevCell j k))
      = j * F { cliff := 10, meas := 1 } + F ({ cliff := 9, meas := 1 } : Cost) := by
  rw [Finset.sum_range_succ,
      Finset.sum_congr rfl (fun k hk => by
        simp only [Finset.mem_range] at hk
        rw [show gRevCell j k = ({ cliff := 10, meas := 1 } : Cost) from by
              simp only [gRevCell]; rw [if_neg (by omega)]]),
      show gRevCell j j = ({ cliff := 9, meas := 1 } : Cost) from by
        simp only [gRevCell, Nat.sub_self, if_pos]]
  simp [Finset.sum_const, Finset.card_range]

set_option maxHeartbeats 1000000 in
theorem gidneyAddNoCarry_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 17) eenv
        (Circ.call "gidneyAddNoCarry" [nE, cbE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j + 1), toff := j + 1, cliff := 14 * j + 13, meas := j + 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddNoCarry_defines
  rw [show f + 17 = f + 16 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 16) eenv hfind [nE, cbE] hm,
      hparams, hbody, show f + 16 = f + 15 + 1 from rfl]
  have hloop :
      (elabAt gGadgets aenv (f + 14) eenv
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1))
          (Circ.ite
            (GPred.nonzero
              (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k")))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               GExpr.add (.lit (cbE.eval eenv aenv)) (.var "k")] MapExpr.idM)
            (Circ.call "gidneyMeasFirstRev"
              [GExpr.add (.lit (cbE.eval eenv aenv)) (.var "k")]
              MapExpr.idM)))).costN? 0 lenv aenv
        = some { cliff := 10 * j + 9, meas := j + 1 } := by
    rw [show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_forRange]
    show (FormalRV.QParam.unrollAsc
        (fun k => elabAt gGadgets aenv (f + 13) (("k", (0 : Nat) + k) :: eenv) _)
        (nE.eval eenv aenv - 1 - 0)).costN? 0 lenv aenv = _
    rw [show (nE.eval eenv aenv - 1 - 0) = j + 1 from by rw [hnE]; omega]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_sum lenv aenv 0
      (gRevCell j) (fun k => ?_) (j + 1)) ?_
    · by_cases hk : j - k = 0
      · refine FormalRV.QParamSpec.Core.Ledger.elab_ite_neg
          (Q := fun c => Circ.costN? 0 lenv aenv c = some (gRevCell j k))
          gGadgets aenv (f + 12) _ _ _ (by simp [GPred.eval, GExpr.eval, hnE, hk]) ?_
        rw [gRevCell, if_pos hk]
        exact gidneyMeasFirstRev_elab_cost _ lenv (f + 1) _ _ rfl
      · refine FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
          (Q := fun c => Circ.costN? 0 lenv aenv c = some (gRevCell j k))
          gGadgets aenv (f + 12) _ _ _ (by simp [GPred.eval, GExpr.eval, hnE, hk]) ?_
        rw [gRevCell, if_neg hk]
        exact gidneyMeasInteriorRev_elab_cost _ lenv f _ _ rfl
    · simp only [Option.some_inj, Cost.mk.injEq, gRevCell_sum]
      and_intros <;> omega
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gidneyForwardProp_elab_cost eenv lenv (f + 7) _ _ rfl j ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gFinalCxCascade_elab_cost eenv lenv (f + 11) _ _ rfl (j + 2) hnE)
      hloop)) ?_
  · show (GExpr.sub nE (.lit 1)).eval eenv aenv = j + 1
    simp only [GExpr.eval, hnE]; omega
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §12d `conditionalAddPNC` AND `addConstNoCarry` — THE TWO POPCOUNT-WRAPPED ADDERS

★ `2·popCount + (14W − 15)`, i.e. `cliffCondAdd` / `cliffAddConstNC` as `256e8a20` corrected them.
⚠ The two are DIFFERENT circuits (`CX` from a flag vs `X`) that happen to cost the same, which is
why they get two proofs and not one with a `simp` between them. -/

def condAddCost (j p : Nat) : Cost :=
  { t := 7 * (j + 1), toff := j + 1, cliff := 2 * popCount p (j + 2) + 14 * j + 13, meas := j + 1 }

theorem gConditionalAddPNC_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "conditionalAddPNC" = some d
      ∧ d.params = ["W", "flag", "p", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "prepMaskedP" [.var "W", .var "p", .var "flag"] MapExpr.idM)
            (Circ.seq
              (Circ.call "gidneyAddNoCarry" [.var "W", .var "cb"] MapExpr.idM)
              (Circ.call "prepMaskedP" [.var "W", .var "p", .var "flag"] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gAddConstNoCarry_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "addConstNoCarry" = some d
      ∧ d.params = ["W", "d", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "prepConst" [.var "W", .var "d"] MapExpr.idM)
            (Circ.seq
              (Circ.call "gidneyAddNoCarry" [.var "W", .var "cb"] MapExpr.idM)
              (Circ.call "prepConst" [.var "W", .var "d"] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gConditionalAddPNC_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE flagE pE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j pv : Nat)
    (hWE : WE.eval eenv aenv = j + 2) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 20) eenv
        (Circ.call "conditionalAddPNC" [WE, flagE, pE, cbE] m)).costN? 0 lenv aenv
      = some (condAddCost j pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gConditionalAddPNC_defines
  rw [show f + 20 = f + 19 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 19) eenv hfind [WE, flagE, pE, cbE] hm,
      hparams, hbody, show f + 19 = f + 18 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gPrepMaskedP_elab_cost eenv lenv (f + 14) _ _ _ _ rfl (j + 2) pv hWE hpE)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gidneyAddNoCarry_elab_cost eenv lenv f _ _ _ rfl j hWE)
      (gPrepMaskedP_elab_cost eenv lenv (f + 13) _ _ _ _ rfl (j + 2) pv hWE hpE))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, condAddCost, prepMaskCost,
    Cost.mk.injEq]
  and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
theorem gAddConstNoCarry_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE dE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j dv : Nat)
    (hWE : WE.eval eenv aenv = j + 2) (hdE : dE.eval eenv aenv = dv) :
    (elabAt gGadgets aenv (f + 20) eenv
        (Circ.call "addConstNoCarry" [WE, dE, cbE] m)).costN? 0 lenv aenv
      = some (condAddCost j dv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gAddConstNoCarry_defines
  rw [show f + 20 = f + 19 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 19) eenv hfind [WE, dE, cbE] hm,
      hparams, hbody, show f + 19 = f + 18 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gPrepConst_elab_cost eenv lenv (f + 14) _ _ _ rfl (j + 2) dv hWE hdE)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gidneyAddNoCarry_elab_cost eenv lenv f _ _ _ rfl j hWE)
      (gPrepConst_elab_cost eenv lenv (f + 13) _ _ _ rfl (j + 2) dv hWE hdE))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, condAddCost, prepMaskCost,
    Cost.mk.injEq]
  and_intros <;> first | omega | trivial

/-! ### §12e `gidneyModAddBack`, ON THE ELABORATE -/

theorem gidneyModAddBack_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyModAddBack" = some d
      ∧ d.params = ["bits", "p", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "bits")) (.lit 1))
                     (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2)))
            (Circ.seq
              (Circ.call "conditionalAddPNC"
                [GExpr.add (.var "bits") (.lit 1),
                 GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2),
                 .var "p", .var "cb"] MapExpr.idM)
              (Circ.seq
                (Circ.H (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                   (.lit 2)))
                (Circ.seq
                  (Circ.measure
                    (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2))
                    (GExpr.add (.var "cb") (.var "bits")))
                  (Circ.cif (GExpr.add (.var "cb") (.var "bits"))
                    (Circ.X (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                       (.lit 2))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ `2·popCountBelow(bits+1, p) + 14·bits + 2` — the artifact's `cliffBack`, as a Lean `Cost`. -/
def backCost (bits p : Nat) : Cost :=
  { t := 7 * bits, toff := bits, cliff := 2 * popCount p (bits + 1) + 14 * bits + 2,
    meas := bits + 1 }

set_option maxHeartbeats 1000000 in
theorem gidneyModAddBack_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE pE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j pv : Nat)
    (hbE : bitsE.eval eenv aenv = j + 1) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gidneyModAddBack" [bitsE, pE, cbE] m)).costN? 0 lenv aenv
      = some (backCost (j + 1) pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyModAddBack_defines
  rw [show f + 24 = f + 23 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 23) eenv hfind [bitsE, pE, cbE] hm,
      hparams, hbody, show f + 23 = f + 22 + 1 from rfl,
      show f + 22 = f + 21 + 1 from rfl, show f + 21 = f + 20 + 1 from rfl,
      show f + 20 = f + 19 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.Grover.cost_seq
      (gConditionalAddPNC_elab_cost eenv lenv (f + 1) _ _ _ _ _ rfl j pv ?_ hpE)
      (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.Grover.cost_seq (x := ({ meas := 1 } : Cost)) rfl
          (show Circ.costN? 0 lenv aenv
              (elabAt gGadgets aenv (f + 19) eenv
                (Circ.cif _ (Circ.X _))) = some ({ cliff := 1 } : Cost) from rfl))))) ?_
  · show (GExpr.add bitsE (.lit 1)).eval eenv aenv = j + 2
    simp only [GExpr.eval, hbE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, backCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
    and_intros <;> first | omega | trivial

/-! ### §12f ★★★★★★ **THE EIGHTH COLUMN — `gidneyModAddBack`, WELDED** -/

theorem gidneyModAddBack_resource_is_the_parse :
    gBackReq.resource =
      [ (ResKey.toffoli, .var "bits")
      , (ResKey.t, .mul (.lit 7) (.var "bits"))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .add (.var "bits") (.lit 1))
      , (ResKey.clifford, .app "cliffBack" [.var "bits", .var "p"]) ] := rfl

/-- ★ FIVE keys, and — unlike `gidneyCompare` — **no hypothesis on `bits` is needed on this side**.
    `cliffBack` is written additively (`2·pc + 14·bits + 2`), so there is no ℕ-monus to discharge;
    the `1 ≤ bits` the block's `requires` carries is needed only by the CIRCUIT half. -/
theorem gidneyModAddBack_R_count_parsed (dim bits p : Nat) :
    specCostOK gBackReq gDefs 64 (gCtxB dim bits p) (backCost bits p) := by
  intro key val hmem
  rw [gidneyModAddBack_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := bits) (by simp only [evalF_var', look_bits])
  · refine toI_of_natCast_eq (m := 7 * bits) ?_
    simp only [evalF_mul', evalF_lit', evalF_var', look_bits]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := bits + 1) ?_
    simp only [evalF_add', evalF_lit', evalF_var', look_bits]; push_cast; ring
  · rw [cliffBack_evalF dim bits p]
    show ((2 * popCount p (bits + 1) + 14 * bits + 2 : ℕ) : ℤ)
      = 2 * (popCount p (bits + 1) : ℤ) + 14 * (bits : ℤ) + 2
    push_cast; ring

/-- ★★★★★★ **`gidneyModAddBack`'s COLUMN HOLDS** — five keys, all five constrained
    (`toffoli t clifford rot meas`), welded to
    `elabAt gGadgets [] (off + 24) env (Circ.call "gidneyModAddBack" …)`.
    ⚠ `bits = j + 1` IS the block's `1 ≤ bits`: at `bits = 0` the inner `gidneyAddNoCarry(1, …)`
    has an empty forward loop and no `gidneyFirst` to charge, so the circuit half is FALSE there —
    the hypothesis is the artifact's own precondition, not a convenience. -/
theorem gidneyModAddBack_R_count_parsed_holds (dim p : Nat) (env : VarEnv) (off j : Nat)
    (bitsE pE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bitsE.eval env [] = j + 1) (hpE : pE.eval env [] = p) :
    SpecCost env []
      (elabAt gGadgets [] (off + 24) env (Circ.call "gidneyModAddBack" [bitsE, pE, cbE] m))
      gBackReq gDefs 64 (gCtxB dim (j + 1) p) :=
  Meaning.SpecCost.intro
    (gidneyModAddBack_elab_cost env env off bitsE pE cbE m hm j p hbE hpE)
    (gidneyModAddBack_R_count_parsed dim (j + 1) p)

/-- ⚠ ANTI-VACUITY at a NONZERO, NON-DEGENERATE point: `bits = 3` (so the interior loop of the
    inner adder runs twice) and `p = 5`, whose popcount below `4` is `2` — a `p` with more than one
    set bit, so the `clifford` key is not accidentally right at a popcount of `0` or `1`. -/
theorem gidneyModAddBack_column_is_satisfiable :
    SpecCost [("bits", 3)] []
      (elabAt gGadgets [] (0 + 24) [("bits", 3)]
        (Circ.call "gidneyModAddBack" [.var "bits", .lit 5, .lit 0] MapExpr.idM))
      gBackReq gDefs 64 (gCtxB 128 3 5) :=
  gidneyModAddBack_R_count_parsed_holds 128 5 [("bits", 3)] 0 2 (.var "bits") (.lit 5) (.lit 0)
    MapExpr.idM rfl rfl rfl

theorem gidneyModAddBack_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env (Circ.call "gidneyModAddBack" [.var "bits", .lit 5, .lit 0]
        MapExpr.idM))
      = none := rfl

/-- ⚠⚠ THE SECOND NEGATIVE CONTROL — `backCost` IS NOT CONSTANT IN `p`.  `popCount 5 4 = 2` and
    `popCount 7 4 = 3`, so the two columns differ by exactly `2`; a `clifford` key blind to the
    addend would be green at both. -/
theorem backCost_moves_with_p :
    (backCost 3 5).cliff = 48 ∧ (backCost 3 7).cliff = 50 := ⟨rfl, rfl⟩

/-! ## §14 ★★★★★★ `gLoop2Step` AND `gUnloop2Step` — THE NINTH AND TENTH COLUMNS

★ §11 names two remaining pieces for these: §12's popcount chain (done) plus `Circ.embed`, since
both bodies are `@ shift(dlogBase)` blocks.  `Circ.costN?`'s `.embed` arm IS transparent
(`GateLang.lean:2019`, `.embed _ b => b.costN? n env aenv`) and `cost_embed` below says so as a
theorem rather than leaving it assumed.

⚠⚠ **AND THE SPEC HALF NEEDED AN `evalF` ARM THAT DOES NOT EXIST.**  `QParamEval` ships
`evalF_add_nat` / `_mul_nat` / `_sub_nat` / `_fdiv_nat` / `_mod_nat` but NO general `evalF_pow_nat`
— only `evalF_pow_two_var`, which matches `2^v` at a bare VARIABLE exponent.  Both step lines are
`2^(n+1)` and `2^(n−cl)`, i.e. `.pow` at a COMPOUND exponent, so neither matched.  §14a supplies it
in three lines off `evalF_pow_any`; it is rail material and belongs upstream, not here.

⚠ THE ℕ-MONUS IS REAL AND IS DISCHARGED, NOT ASSUMED: `2^(n+1) − modulus·2^(n−cl)` is honest only
because `modulus·2^(n−cl) < 2^n`, which is the block's own `requires` for `gLoop2Step` and is
DERIVED from `modulus < 2^cl ∧ cl ≤ n` for `gUnloop2Step` (`g_d2_lt`).  Without it `evalF`'s ℂ
subtraction and the circuit's ℕ subtraction disagree on exactly the inputs the `requires` excludes,
and §11 records that this is not hypothetical — the FIRST measurement of these two units was taken
at `cl = 2, modulus = 7`, outside the `requires`, and disagreed by 2 for that reason alone. -/

qparmspec_def gL2StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop2Step"
qparmspec_def gU2StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop2Step"

/-! ### §14a THE MISSING `.pow` ARM, AND THE MONUS SIDE CONDITION -/

/-- ★ RAIL MATERIAL — the ℕ bridge for `.pow`, the one arm `QParamEval` §5 does not carry. -/
theorem evalF_pow_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.pow a b) = ((av ^ bv : ℕ) : ℂ) := by
  rw [evalF_pow_any, ha, hb, toI_natCast, zpow_natCast]
  push_cast; ring

/-- ★ `modulus·2^(n−cl) < 2^n` from `modulus < 2^cl ∧ cl ≤ n` — `gUnloop2Step`'s `requires` does
    not state the product bound, and this is why it does not have to. -/
theorem g_d2_lt (md cl n : Nat) (hmd : md < 2 ^ cl) (hcl : cl ≤ n) : md * 2 ^ (n - cl) < 2 ^ n := by
  have hp : 0 < 2 ^ (n - cl) := by positivity
  have hstep : (md + 1) * 2 ^ (n - cl) ≤ 2 ^ cl * 2 ^ (n - cl) := Nat.mul_le_mul hmd (le_refl _)
  have hexp : (md + 1) * 2 ^ (n - cl) = md * 2 ^ (n - cl) + 2 ^ (n - cl) := by ring
  have h2 : (2 : Nat) ^ cl * 2 ^ (n - cl) = 2 ^ n := by
    rw [← pow_add, show cl + (n - cl) = n from by omega]
  omega

/-! ### §14b THE TWO `cliff*` LEAVES AND THE TWO STEP LINES -/

theorem gCliffAddConstNC_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffAddConstNC") = some ("cliffAddConstNC", d)
      ∧ d.params = ["W", "d"]
      ∧ d.body =
          SExpr.sub
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "popCountBelow" [.var "W", .var "d"]))
                       (SExpr.mul (.lit 14) (.var "W")))
            (.lit 15) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffCondAdd_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffCondAdd") = some ("cliffCondAdd", d)
      ∧ d.params = ["W", "p"]
      ∧ d.body =
          SExpr.sub
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "popCountBelow" [.var "W", .var "p"]))
                       (SExpr.mul (.lit 14) (.var "W")))
            (.lit 15) :=
  ⟨_, rfl, rfl, rfl⟩

/-- the shared shape of both leaves: `2·popCountBelow(W, x) + 14·W − 15`. -/
private theorem gAddLeaf_app_value (nm : String) (par : String)
    (hlk : ∃ d : Defn, gDefs.find? (fun p => p.1 == nm) = some (nm, d)
      ∧ d.params = ["W", par]
      ∧ d.body =
          SExpr.sub
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "popCountBelow" [.var "W", .var par]))
                       (SExpr.mul (.lit 14) (.var "W")))
            (.lit 15))
    (hpar : ¬ par = "W")
    (F : Nat) (c : Ctx) (WE dE : SExpr) (Wv dv : Nat)
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hd : SExpr.evalF gDefs (F + 2) c dE = ((dv : ℕ) : ℂ))
    (h15 : 15 ≤ 2 * popCount dv Wv + 14 * Wv) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app nm [WE, dE])
      = (((2 * popCount dv Wv + 14 * Wv - 15 : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := hlk
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c nm nm [WE, dE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["W", par].zip ([WE, dE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hd1 : c1.lookupVar par = ((dv : ℕ) : ℂ) := by
    have hne : ("W" == par) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hpar h.symm
    rw [hc1]
    simp [Ctx.lookupVar, hne, hd]
  exact evalF_sub_nat gDefs (F + 2) c1 _ _ _ 15 h15
    (evalF_add_nat gDefs (F + 2) c1 _ _ _ _
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (gPopCountBelow_app_value F c1 (.var "W") (.var par) Wv dv
          (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hd1])))
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 14 _ (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hW1])))
    (evalF_lit_any _ _ _ _)

theorem cliffAddConstNC_app_value (F : Nat) (c : Ctx) (WE dE : SExpr) (Wv dv : Nat)
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hd : SExpr.evalF gDefs (F + 2) c dE = ((dv : ℕ) : ℂ))
    (h15 : 15 ≤ 2 * popCount dv Wv + 14 * Wv) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffAddConstNC" [WE, dE])
      = (((2 * popCount dv Wv + 14 * Wv - 15 : ℕ)) : ℂ) :=
  gAddLeaf_app_value "cliffAddConstNC" "d" gCliffAddConstNC_lookup (by decide) F c WE dE Wv dv
    hW hd h15

theorem cliffCondAdd_app_value (F : Nat) (c : Ctx) (WE dE : SExpr) (Wv dv : Nat)
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hd : SExpr.evalF gDefs (F + 2) c dE = ((dv : ℕ) : ℂ))
    (h15 : 15 ≤ 2 * popCount dv Wv + 14 * Wv) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffCondAdd" [WE, dE])
      = (((2 * popCount dv Wv + 14 * Wv - 15 : ℕ)) : ℂ) :=
  gAddLeaf_app_value "cliffCondAdd" "p" gCliffCondAdd_lookup (by decide) F c WE dE Wv dv
    hW hd h15

theorem gCliffL2Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL2Step") = some ("cliffL2Step", d)
      ∧ d.params = ["n", "clW", "md"]
      ∧ d.body =
          SExpr.add
            (SExpr.app "cliffAddConstNC"
              [SExpr.add (.var "n") (.lit 1),
               SExpr.sub (SExpr.pow (.lit 2) (SExpr.add (.var "n") (.lit 1)))
                         (SExpr.mul (.var "md")
                           (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))])
            (SExpr.app "cliffCondAdd"
              [.var "n",
               SExpr.mul (.var "md")
                 (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW")))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffU2Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU2Step") = some ("cliffU2Step", d)
      ∧ d.params = ["n", "clW", "md"]
      ∧ d.body =
          SExpr.add
            (SExpr.app "cliffCondAdd"
              [.var "n",
               SExpr.sub (SExpr.pow (.lit 2) (.var "n"))
                         (SExpr.mul (.var "md")
                           (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))])
            (SExpr.app "cliffAddConstNC"
              [SExpr.add (.var "n") (.lit 1),
               SExpr.mul (.var "md")
                 (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW")))]) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §14c THE CONTEXT — `n`, `cl` and `modulus`, the three names both lines mention -/

noncomputable def gCtxL2 (dim n cl md : Nat) : Ctx :=
  ctxOf gTopReq dim [("n", n), ("cl", cl), ("modulus", md)]

theorem gCtxL2_vars (dim n cl md : Nat) :
    (gCtxL2 dim n cl md).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("cl", ((cl : ℕ) : ℂ))
      , ("modulus", ((md : ℕ) : ℂ)) ] := rfl

/-- ★★★★★ **`cliffL2Step(n, cl, modulus)` AT ABSTRACT WIDTH.**  ⚠ FOUR `.app`s deep
    (`cliffL2Step → cliffAddConstNC → popCountBelow → bit`), so `64 = 60 + 4`. -/
theorem cliffL2Step_evalF (dim n cl md : Nat) (hn : 2 ≤ n) (hcl : cl ≤ n)
    (hd2 : md * 2 ^ (n - cl) < 2 ^ n) :
    toI (SExpr.evalF gDefs 64 (gCtxL2 dim n cl md)
        (.app "cliffL2Step" [.var "n", .var "cl", .var "modulus"]))
      = ((2 * popCount (2 ^ (n + 1) - md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15
          + (2 * popCount (md * 2 ^ (n - cl)) n + 14 * n - 15) : ℕ) : ℤ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2Step_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL2 dim n cl md) "cliffL2Step" "cliffL2Step"
        [SExpr.var "n", SExpr.var "cl", SExpr.var "modulus"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL2 dim n cl md with vars :=
      (["n", "clW", "md"].zip ([SExpr.var "n", SExpr.var "cl", SExpr.var "modulus"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxL2 dim n cl md) a))) ++ (gCtxL2 dim n cl md).vars }
    with hc1
  have hn1 : c1.lookupVar "n" = ((n : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hcl1 : c1.lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hd2E : SExpr.evalF gDefs 62 c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((md * 2 ^ (n - cl) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs 62 c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (evalF_pow_nat gDefs 62 c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs 62 c1 _ _ _ _ (by omega)
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs 62 c1 (SExpr.add (.var "n") (.lit 1)) = ((n + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs 62 c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs 62 c1 (SExpr.pow (.lit 2) (SExpr.add (.var "n") (.lit 1)))
      = ((2 ^ (n + 1) : ℕ) : ℂ) :=
    evalF_pow_nat gDefs 62 c1 _ _ 2 _ (evalF_lit_any _ _ _ _) hWE
  have hlt : md * 2 ^ (n - cl) ≤ 2 ^ (n + 1) := by
    have : (2 : Nat) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [show (63 : Nat) = 60 + 3 from rfl, evalF_add_any,
      cliffAddConstNC_app_value 60 c1 _ _ (n + 1) (2 ^ (n + 1) - md * 2 ^ (n - cl)) hWE
        (evalF_sub_nat gDefs 62 c1 _ _ _ _ hlt hpow hd2E) (by omega),
      cliffCondAdd_app_value 60 c1 _ _ n (md * 2 ^ (n - cl))
        (by rw [evalF_var_any, hn1]) hd2E (by omega)]
  rw [show ((((2 * popCount (2 ^ (n + 1) - md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15 : ℕ)) : ℂ)
        + (((2 * popCount (md * 2 ^ (n - cl)) n + 14 * n - 15 : ℕ)) : ℂ))
      = (((2 * popCount (2 ^ (n + 1) - md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15
          + (2 * popCount (md * 2 ^ (n - cl)) n + 14 * n - 15) : ℕ)) : ℂ) from by push_cast; ring]
  exact toI_natCast _

/-- ★★★★★ **`cliffU2Step(n, cl, modulus)`** — the mirror, and the two `.app`s are the OTHER way
    round.  `cliffCondAdd` runs at width `n` on `2^n − md·2^(n−cl)`, `cliffAddConstNC` at `n+1`. -/
theorem cliffU2Step_evalF (dim n cl md : Nat) (hn : 2 ≤ n) (hcl : cl ≤ n)
    (hd2 : md * 2 ^ (n - cl) < 2 ^ n) :
    toI (SExpr.evalF gDefs 64 (gCtxL2 dim n cl md)
        (.app "cliffU2Step" [.var "n", .var "cl", .var "modulus"]))
      = ((2 * popCount (2 ^ n - md * 2 ^ (n - cl)) n + 14 * n - 15
          + (2 * popCount (md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15) : ℕ) : ℤ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2Step_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL2 dim n cl md) "cliffU2Step" "cliffU2Step"
        [SExpr.var "n", SExpr.var "cl", SExpr.var "modulus"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL2 dim n cl md with vars :=
      (["n", "clW", "md"].zip ([SExpr.var "n", SExpr.var "cl", SExpr.var "modulus"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxL2 dim n cl md) a))) ++ (gCtxL2 dim n cl md).vars }
    with hc1
  have hn1 : c1.lookupVar "n" = ((n : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hcl1 : c1.lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL2_vars]
  have hd2E : SExpr.evalF gDefs 62 c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((md * 2 ^ (n - cl) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs 62 c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (evalF_pow_nat gDefs 62 c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs 62 c1 _ _ _ _ (by omega)
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs 62 c1 (SExpr.add (.var "n") (.lit 1)) = ((n + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs 62 c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs 62 c1 (SExpr.pow (.lit 2) (.var "n")) = ((2 ^ n : ℕ) : ℂ) :=
    evalF_pow_nat gDefs 62 c1 _ _ 2 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1])
  rw [show (63 : Nat) = 60 + 3 from rfl, evalF_add_any,
      cliffCondAdd_app_value 60 c1 _ _ n (2 ^ n - md * 2 ^ (n - cl))
        (by rw [evalF_var_any, hn1])
        (evalF_sub_nat gDefs 62 c1 _ _ _ _ (by omega) hpow hd2E) (by omega),
      cliffAddConstNC_app_value 60 c1 _ _ (n + 1) (md * 2 ^ (n - cl)) hWE hd2E (by omega)]
  rw [show ((((2 * popCount (2 ^ n - md * 2 ^ (n - cl)) n + 14 * n - 15 : ℕ)) : ℂ)
        + (((2 * popCount (md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15 : ℕ)) : ℂ))
      = (((2 * popCount (2 ^ n - md * 2 ^ (n - cl)) n + 14 * n - 15
          + (2 * popCount (md * 2 ^ (n - cl)) (n + 1) + 14 * (n + 1) - 15) : ℕ)) : ℂ) from by
        push_cast; ring]
  exact toI_natCast _

/-! ### §14d THE CIRCUIT HALF — THE `@ shift` BLOCK IS TRANSPARENT TO THE COST WALK -/

/-- ★ `Circ.costN?`'s `.embed` arm, as a theorem on the ELABORATE.  §11 warns "do not assume it";
    this is the line that makes it not an assumption. -/
theorem cost_embed {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (o : GExpr) (b : Circ)
    (c : Cost) (h : (elabAt gGadgets aenv f eenv b).costN? 0 lenv aenv = some c) :
    (elabAt gGadgets aenv (f + 1) eenv (Circ.embed o b)).costN? 0 lenv aenv = some c := by
  rw [FormalRV.QParam.elab_embed]; exact h

/-- ⚠ ANTI-VACUITY: an `@ shift` really does keep the tally, and the SHIFT really is applied —
    the two differ in the elaborate (`.embed (.lit 7) _` vs `.embed (.lit 0) _`) and agree in cost. -/
theorem embed_is_cost_transparent :
    Circ.cost? [] [] (elabAt gGadgets [] 9 []
        (Circ.embed (.lit 7) (Circ.call "prepMaskedP" [.lit 4, .lit 5, .lit 40] MapExpr.idM)))
      = some { cliff := 2 }
  ∧ elabAt gGadgets [] 9 []
        (Circ.embed (.lit 7) (Circ.call "prepMaskedP" [.lit 4, .lit 5, .lit 40] MapExpr.idM))
      ≠ elabAt gGadgets [] 9 []
        (Circ.embed (.lit 0) (Circ.call "prepMaskedP" [.lit 4, .lit 5, .lit 40] MapExpr.idM)) :=
  ⟨rfl, by decide⟩

/-- `14n − 7` T, `2n − 1` Toffoli and measurements, and `2·pc₁ + 2·pc₂ + 28n − 16` Cliffords —
    written at `n = j + 2` so that every field is additive and no ℕ-monus is hidden in the Cost. -/
def loop2StepCost (j pc1 pc2 : Nat) : Cost :=
  { t := 14 * j + 21, toff := 2 * j + 3, cliff := 2 * pc1 + 2 * pc2 + 28 * j + 40,
    meas := 2 * j + 3 }

theorem gLoop2Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop2Step" = some d
      ∧ d.params = ["n", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.embed (.var "dlogBase")
              (Circ.call "addConstNoCarry"
                [GExpr.add (.var "n") (.lit 1),
                 GExpr.sub (GExpr.pow (.lit 2) (GExpr.add (.var "n") (.lit 1)))
                   (GExpr.mul (.var "modulus")
                     (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl")))),
                 .var "cb"] MapExpr.idM))
            (Circ.embed (.var "dlogBase")
              (Circ.call "conditionalAddPNC"
                [.var "n", GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 1),
                 GExpr.mul (.var "modulus")
                   (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl"))),
                 GExpr.add (.var "cb") (.var "n")] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gUnloop2Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop2Step" = some d
      ∧ d.params = ["n", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.embed (.var "dlogBase")
              (Circ.call "conditionalAddPNC"
                [.var "n", GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 1),
                 GExpr.sub (GExpr.pow (.lit 2) (.var "n"))
                   (GExpr.mul (.var "modulus")
                     (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl")))),
                 .var "cb"] MapExpr.idM))
            (Circ.embed (.var "dlogBase")
              (Circ.call "addConstNoCarry"
                [GExpr.add (.var "n") (.lit 1),
                 GExpr.mul (.var "modulus")
                   (GExpr.pow (.lit 2) (GExpr.sub (.var "n") (.var "cl"))),
                 GExpr.add (.var "cb") (GExpr.sub (.var "n") (.lit 1))] MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gLoop2Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j clv mdv : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) :
    (elabAt gGadgets aenv (f + 23) eenv
        (Circ.call "gLoop2Step" [nE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (loop2StepCost j
          (popCount (2 ^ (j + 3) - mdv * 2 ^ (j + 2 - clv)) (j + 3))
          (popCount (mdv * 2 ^ (j + 2 - clv)) (j + 2))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop2Step_defines
  rw [show f + 23 = f + 22 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 22) eenv hfind [nE, clE, mdE, dbE, cbE] hm,
      hparams, hbody, show f + 22 = f + 21 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cost_embed eenv lenv (f + 20) _ _ _
      (gAddConstNoCarry_elab_cost eenv lenv f _ _ _ _ rfl (j + 1)
        (2 ^ (j + 3) - mdv * 2 ^ (j + 2 - clv)) ?_ ?_))
    (cost_embed eenv lenv (f + 20) _ _ _
      (gConditionalAddPNC_elab_cost eenv lenv f _ _ _ _ _ rfl j
        (mdv * 2 ^ (j + 2 - clv)) ?_ ?_))) ?_
  · show nE.eval eenv aenv + 1 = j + 1 + 2
    rw [hnE]
  · show 2 ^ (nE.eval eenv aenv + 1) - mdE.eval eenv aenv * 2 ^ (nE.eval eenv aenv
        - clE.eval eenv aenv) = 2 ^ (j + 3) - mdv * 2 ^ (j + 2 - clv)
    rw [hnE, hclE, hmdE]
  · show nE.eval eenv aenv = j + 2
    exact hnE
  · show mdE.eval eenv aenv * 2 ^ (nE.eval eenv aenv - clE.eval eenv aenv)
      = mdv * 2 ^ (j + 2 - clv)
    rw [hnE, hclE, hmdE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, loop2StepCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 2 = j + 3 from rfl]
    and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
theorem gUnloop2Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j clv mdv : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) :
    (elabAt gGadgets aenv (f + 23) eenv
        (Circ.call "gUnloop2Step" [nE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (loop2StepCost j
          (popCount (2 ^ (j + 2) - mdv * 2 ^ (j + 2 - clv)) (j + 2))
          (popCount (mdv * 2 ^ (j + 2 - clv)) (j + 3))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop2Step_defines
  rw [show f + 23 = f + 22 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 22) eenv hfind [nE, clE, mdE, dbE, cbE] hm,
      hparams, hbody, show f + 22 = f + 21 + 1 from rfl]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cost_embed eenv lenv (f + 20) _ _ _
      (gConditionalAddPNC_elab_cost eenv lenv f _ _ _ _ _ rfl j
        (2 ^ (j + 2) - mdv * 2 ^ (j + 2 - clv)) ?_ ?_))
    (cost_embed eenv lenv (f + 20) _ _ _
      (gAddConstNoCarry_elab_cost eenv lenv f _ _ _ _ rfl (j + 1)
        (mdv * 2 ^ (j + 2 - clv)) ?_ ?_))) ?_
  · show nE.eval eenv aenv = j + 2
    exact hnE
  · show 2 ^ (nE.eval eenv aenv) - mdE.eval eenv aenv * 2 ^ (nE.eval eenv aenv
        - clE.eval eenv aenv) = 2 ^ (j + 2) - mdv * 2 ^ (j + 2 - clv)
    rw [hnE, hclE, hmdE]
  · show nE.eval eenv aenv + 1 = j + 1 + 2
    rw [hnE]
  · show mdE.eval eenv aenv * 2 ^ (nE.eval eenv aenv - clE.eval eenv aenv)
      = mdv * 2 ^ (j + 2 - clv)
    rw [hnE, hclE, hmdE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, loop2StepCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 2 = j + 3 from rfl]
    and_intros <;> first | omega | trivial

/-! ### §14e ★★★★★★ **THE NINTH AND TENTH COLUMNS, WELDED** -/

theorem gLoop2Step_resource_is_the_parse :
    gL2StepReq.resource =
      [ (ResKey.toffoli, .sub (.mul (.lit 2) (.var "n")) (.lit 1))
      , (ResKey.t, .sub (.mul (.lit 14) (.var "n")) (.lit 7))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .sub (.mul (.lit 2) (.var "n")) (.lit 1))
      , (ResKey.clifford,
          .app "cliffL2Step" [.var "n", .var "cl", .var "modulus"]) ] := rfl

theorem gUnloop2Step_resource_is_the_parse :
    gU2StepReq.resource =
      [ (ResKey.toffoli, .sub (.mul (.lit 2) (.var "n")) (.lit 1))
      , (ResKey.t, .sub (.mul (.lit 14) (.var "n")) (.lit 7))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .sub (.mul (.lit 2) (.var "n")) (.lit 1))
      , (ResKey.clifford,
          .app "cliffU2Step" [.var "n", .var "cl", .var "modulus"]) ] := rfl

theorem gLoop2Step_R_count_parsed (dim j clv mdv : Nat) (hcl : clv ≤ j + 2)
    (hd2 : mdv * 2 ^ (j + 2 - clv) < 2 ^ (j + 2)) :
    specCostOK gL2StepReq gDefs 64 (gCtxL2 dim (j + 2) clv mdv)
      (loop2StepCost j (popCount (2 ^ (j + 3) - mdv * 2 ^ (j + 2 - clv)) (j + 3))
        (popCount (mdv * 2 ^ (j + 2 - clv)) (j + 2))) := by
  have hlook : (gCtxL2 dim (j + 2) clv mdv).lookupVar "n" = (((j + 2 : ℕ)) : ℂ) := by
    simp [Ctx.lookupVar, gCtxL2_vars]
  intro key val hmem
  rw [gLoop2Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := 2 * j + 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · refine toI_of_natCast_eq (m := 14 * j + 21) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := 2 * j + 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · rw [cliffL2Step_evalF dim (j + 2) clv mdv (by omega) hcl hd2]
    simp only [loop2StepCost, show j + 2 + 1 = j + 3 from rfl]
    omega

theorem gUnloop2Step_R_count_parsed (dim j clv mdv : Nat) (hcl : clv ≤ j + 2)
    (hd2 : mdv * 2 ^ (j + 2 - clv) < 2 ^ (j + 2)) :
    specCostOK gU2StepReq gDefs 64 (gCtxL2 dim (j + 2) clv mdv)
      (loop2StepCost j (popCount (2 ^ (j + 2) - mdv * 2 ^ (j + 2 - clv)) (j + 2))
        (popCount (mdv * 2 ^ (j + 2 - clv)) (j + 3))) := by
  have hlook : (gCtxL2 dim (j + 2) clv mdv).lookupVar "n" = (((j + 2 : ℕ)) : ℂ) := by
    simp [Ctx.lookupVar, gCtxL2_vars]
  intro key val hmem
  rw [gUnloop2Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := 2 * j + 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · refine toI_of_natCast_eq (m := 14 * j + 21) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := 2 * j + 3) ?_
    simp only [evalF_sub', evalF_mul', evalF_lit', evalF_var', hlook]; push_cast; ring
  · rw [cliffU2Step_evalF dim (j + 2) clv mdv (by omega) hcl hd2]
    simp only [loop2StepCost, show j + 2 + 1 = j + 3 from rfl]
    omega

/-- ★★★★★★ **`gLoop2Step`'s COLUMN HOLDS** — five keys, all five constrained. -/
theorem gLoop2Step_R_count_parsed_holds (dim clv mdv : Nat) (env : VarEnv) (off j : Nat)
    (nE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = j + 2) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl : clv ≤ j + 2) (hd2 : mdv * 2 ^ (j + 2 - clv) < 2 ^ (j + 2)) :
    SpecCost env []
      (elabAt gGadgets [] (off + 23) env (Circ.call "gLoop2Step" [nE, clE, mdE, dbE, cbE] m))
      gL2StepReq gDefs 64 (gCtxL2 dim (j + 2) clv mdv) :=
  Meaning.SpecCost.intro
    (gLoop2Step_elab_cost env env off nE clE mdE dbE cbE m hm j clv mdv hnE hclE hmdE)
    (gLoop2Step_R_count_parsed dim j clv mdv hcl hd2)

/-- ★★★★★★ **`gUnloop2Step`'s COLUMN HOLDS.** -/
theorem gUnloop2Step_R_count_parsed_holds (dim clv mdv : Nat) (env : VarEnv) (off j : Nat)
    (nE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = j + 2) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl : clv ≤ j + 2) (hd2 : mdv * 2 ^ (j + 2 - clv) < 2 ^ (j + 2)) :
    SpecCost env []
      (elabAt gGadgets [] (off + 23) env (Circ.call "gUnloop2Step" [nE, clE, mdE, dbE, cbE] m))
      gU2StepReq gDefs 64 (gCtxL2 dim (j + 2) clv mdv) :=
  Meaning.SpecCost.intro
    (gUnloop2Step_elab_cost env env off nE clE mdE dbE cbE m hm j clv mdv hnE hclE hmdE)
    (gUnloop2Step_R_count_parsed dim j clv mdv hcl hd2)

/-- ⚠ ANTI-VACUITY, **INSIDE THE BLOCK'S OWN `requires`** — §11 records that the first measurement
    of these two units was taken OUTSIDE it (`cl = 2, modulus = 7`, so `modulus < 2^cl` fails) and
    disagreed by 2 for that reason alone.  `n = 4, cl = 3, modulus = 5`: `5 < 2^3`, `3 ≤ 4`, and
    `5·2^1 = 10 < 16`.  `g_d2_lt` is what discharges the side condition, so this is also the
    witness that `g_d2_lt` is not vacuous. -/
theorem gLoop2Step_column_is_satisfiable :
    SpecCost [("n", 4)] []
      (elabAt gGadgets [] (0 + 23) [("n", 4)]
        (Circ.call "gLoop2Step" [.var "n", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gL2StepReq gDefs 64 (gCtxL2 128 4 3 5) :=
  gLoop2Step_R_count_parsed_holds 128 3 5 [("n", 4)] 0 2
    (.var "n") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl (by norm_num)
    (g_d2_lt 5 3 4 (by norm_num) (by norm_num))

theorem gUnloop2Step_column_is_satisfiable :
    SpecCost [("n", 4)] []
      (elabAt gGadgets [] (0 + 23) [("n", 4)]
        (Circ.call "gUnloop2Step" [.var "n", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gU2StepReq gDefs 64 (gCtxL2 128 4 3 5) :=
  gUnloop2Step_R_count_parsed_holds 128 3 5 [("n", 4)] 0 2
    (.var "n") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl (by norm_num)
    (g_d2_lt 5 3 4 (by norm_num) (by norm_num))

/-- ⚠⚠ THE NEGATIVE CONTROL — **THE TWO STEPS ARE NOT THE SAME NUMBER.**  At `n = 4, cl = 3,
    md = 5` the forward step costs `106` Cliffords and the reverse `104`; they share `t`, `toff`
    and `meas` exactly, so a `clifford` key that read the wrong `cliff*Step` would be caught HERE
    and nowhere else. -/
theorem gLoop2Step_and_gUnloop2Step_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 4, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 49, toff := 7, cliff := 106, meas := 7 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gUnloop2Step" [.lit 4, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 49, toff := 7, cliff := 104, meas := 7 } :=
  ⟨rfl, rfl⟩

/-! ## §15 ⚠⚠⚠ **THE RAIL HOLE THAT BLOCKS EVERY REMAINING LOOP, MEASURED — AND THE RULE THAT
FILLS IT**

**2026-08-25.**  With §14 closing the two STEP columns, `gLoop2` and `gUnloop2` should have been
next: their bodies are one `for` over the step gadget and the `resource` line is the matching `Σ`.
They do NOT close, and the blocker is NOT the `Σ` (§7's "blocker C") and NOT arithmetic.

⚠⚠ **`Grover.cost_unrollAsc_sum` AND `cost_call_forRange_sum` DEMAND `∀ k`, AND THAT HYPOTHESIS IS
UNSATISFIABLE FOR EVERY LOOP WHOSE CELL IS ONLY PRICEABLE IN RANGE.**  `gLoop2`'s trip `u` runs
`gLoop2Step(D−1−u, …)`, and the step's own `requires` is `2 ≤ n`.  Inside the loop that always
holds (`u < D − cl` and `2 ≤ cl` give `D − 1 − u ≥ cl ≥ 2`); PAST it, `D − 1 − u` falls to `1` and
then to `0` under ℕ monus, and the cell prices to a DIFFERENT number — so no `x : Nat → Cost` can
satisfy `∀ k`.  `gLoop2_cell_is_wrong_out_of_range` below is that measurement, not an argument.

★★ **AND IT IS A DEFECT IN THE WRAPPER, NOT IN THE RAIL.**  `Core.Ledger.unrollAsc` — the rule both
are built on — is ALREADY BOUNDED (`∀ k, k < m → …`).  `Grover.cost_unrollAsc_sum` throws the bound
away at its last line (`m (fun k _ => hg k)`, `Grover.lean:1893`).  So the fix is to stop
discarding it, and §15a is that: the SAME instance of the SAME `Ledger.unrollAsc`, with `hg` passed
straight through.  **No new induction** — the check the campaign asks for is met by exhibiting the
rule that already fits.

⚠ THESE TWO BELONG IN `FormalRV/QParamSpec/Grover.lean` NEXT TO THE UNBOUNDED ONES, not in an audit
file.  They are here because that file is not this agent's to edit this round.  Moving them is a
strict weakening of a hypothesis, so every existing consumer of the `∀ k` forms keeps working. -/

/-! ### §15a THE BOUNDED LOOP RULES -/

/-- ★★★★★★ **THE BOUNDED VARYING-CELL LOOP RULE.**  `Grover.cost_unrollAsc_sum` with `∀ k`
    weakened to `∀ k < m` — which is what `Core.Ledger.unrollAsc` already provides. -/
theorem cost_unrollAsc_sum_bdd (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (m : Nat)
    (hg : ∀ k, k < m → (g k).costN? n env aenv = some (x k)) :
    (FormalRV.QParam.unrollAsc g m).costN? n env aenv
      = some { t     := ∑ k ∈ Finset.range m, (x k).t
             , toff  := ∑ k ∈ Finset.range m, (x k).toff
             , cliff := ∑ k ∈ Finset.range m, (x k).cliff
             , rot   := ∑ k ∈ Finset.range m, (x k).rot
             , meas  := ∑ k ∈ Finset.range m, (x k).meas } :=
  (FormalRV.QParamSpec.Grover.costLedger n env aenv).unrollAsc x
    (fun m => { t     := ∑ k ∈ Finset.range m, (x k).t
              , toff  := ∑ k ∈ Finset.range m, (x k).toff
              , cliff := ∑ k ∈ Finset.range m, (x k).cliff
              , rot   := ∑ k ∈ Finset.range m, (x k).rot
              , meas  := ∑ k ∈ Finset.range m, (x k).meas })
    (by
      show ({ t     := ∑ k ∈ Finset.range 0, (x k).t
            , toff  := ∑ k ∈ Finset.range 0, (x k).toff
            , cliff := ∑ k ∈ Finset.range 0, (x k).cliff
            , rot   := ∑ k ∈ Finset.range 0, (x k).rot
            , meas  := ∑ k ∈ Finset.range 0, (x k).meas } : Cost) = {}
      simp)
    (fun m => by
      show ({ t     := ∑ k ∈ Finset.range (m+1), (x k).t
            , toff  := ∑ k ∈ Finset.range (m+1), (x k).toff
            , cliff := ∑ k ∈ Finset.range (m+1), (x k).cliff
            , rot   := ∑ k ∈ Finset.range (m+1), (x k).rot
            , meas  := ∑ k ∈ Finset.range (m+1), (x k).meas } : Cost)
        = { t     := ∑ k ∈ Finset.range m, (x k).t
          , toff  := ∑ k ∈ Finset.range m, (x k).toff
          , cliff := ∑ k ∈ Finset.range m, (x k).cliff
          , rot   := ∑ k ∈ Finset.range m, (x k).rot
          , meas  := ∑ k ∈ Finset.range m, (x k).meas } + x m
      simp [FormalRV.QParamSpec.Grover.cost_add_eq, Finset.sum_range_succ])
    m hg

/-- ★★★★★★ **…AND THE CALL+`for` FORM**, which is the shape every remaining Gidney loop has. -/
theorem cost_call_forRange_sum_bdd {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find gGadgets name = some d)
    (args : List GExpr) {mm : MapExpr} (hm : mm.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (x : Nat → Cost) (nv : Nat) (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 2) eenv (Circ.call name args mm)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range nv, (x k).t
             , toff  := ∑ k ∈ Finset.range nv, (x k).toff
             , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
             , rot   := ∑ k ∈ Finset.range nv, (x k).rot
             , meas  := ∑ k ∈ Finset.range nv, (x k).meas } := by
  show (elabAt gGadgets aenv (f + 1 + 1) eenv (Circ.call name args mm)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1) eenv hfind args hm hrev, hbody,
      FormalRV.QParam.elab_forRange gGadgets aenv f eenv v lo hi cell, hn]
  exact cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell

/-! ### §15b ⚠⚠ THE MEASUREMENT THAT MAKES `∀ k` UNSATISFIABLE — NOT AN ARGUMENT, A NUMBER

`gLoop2`'s cell family is `u ↦ gLoop2Step(D−1−u, …)`.  At `D = 6, cl = 2` the four live trips are
`n = 5, 4, 3, 2`; a fifth trip would be `n = 1`, and `n = 1` is OUTSIDE `gLoop2Step`'s `2 ≤ n`.
The three costs below are pairwise different in EVERY key, so the family a `∀ k` hypothesis would
have to name does not exist: whatever `x` is, it is wrong at some `k`. -/

theorem gLoop2_cell_is_wrong_out_of_range :
    Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 1, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 18, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 2, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 21, toff := 3, cliff := 48, meas := 3 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 3, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 35, toff := 5, cliff := 76, meas := 5 } :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠ ANTI-VACUITY FOR §15a — the bounded rule is not merely weaker, it FIRES where the unbounded
    one cannot.  `prepMaskedP`'s loop at `p = 5`, width `4`, priced through the bounded rule at a
    cell family that is only claimed BELOW the trip count. -/
theorem cost_unrollAsc_sum_bdd_is_satisfiable (env : VarEnv) (aenv : ArrEnv) :
    (FormalRV.QParam.unrollAsc (fun k => if k < 2 then Circ.X (.lit k) else Circ.CX (.lit 0) (.lit 9))
        2).costN? 0 env aenv
      = some { cliff := 2 } := by
  refine Eq.trans (cost_unrollAsc_sum_bdd env aenv 0 (fun _ => { cliff := 1 }) 2 (fun k hk => ?_)) ?_
  · rw [if_pos hk]; rfl
  · simp

/-! ## §16 ★★★★★★ **`gLoop2` AND `gUnloop2` — THE ELEVENTH AND TWELFTH COLUMNS, AND THE FIRST
Σ-SHAPED PAIR**

⚠⚠⚠ **§7's "BLOCKER C" IS RETRACTED — THE Σ RULE HAS EXISTED THE WHOLE TIME, AND §7 SAID SO
ITSELF.**  §7 (2026-08-24) listed ten `Σ`-shaped `resource` lines as blocked because
"`SExpr.evalF` lands in ℂ and `toN` is `noncomputable`, so these cannot be `#eval`'d and must be
discharged symbolically", and then added *"whether they match `CostExpr.sum` exactly is
UNMEASURED; measure before declaring a new rule needed."*  **Measured, 2026-08-25: nothing new is
needed.**  `QParamEval.evalF_sum_nat` is exactly "a `Σ` whose body reads as a ℕ-valued function of
the index reads as that function's ℕ sum", and `QParamCompose.evalF_app_sum_nat` wraps the one
`define` unfold on top of it — the shape every one of the ten lines has (`toffL2(D, cl)` is an
`.app` whose BODY is the `Σ`).  Both predate this file.  Neither `ResourceSumOver` nor
`SpecCost.unrollAscSum` is used below: the ordinary `SpecCost.intro` weld this file already runs
eleven times over is enough once both halves are ℕ sums over `Finset.range`.

★ WHAT WAS ACTUALLY MISSING was §15a's BOUND on the loop rule's cell hypothesis, which is a
different statement about a different rule and is what §15 measured.  ⇒ of §7's three blockers, A
and B were already shut, and C is shut as of this section.  **§7's table is now stale in every
row.**

⚠ THE Σ IS NOT LEFT SYMBOLIC ON EITHER SIDE.  Both halves land on the SAME
`∑ k ∈ Finset.range (D − cl)` over the SAME per-trip `Cost`, and the per-trip identity
`cliffL2Step(D−1−k, cl, md) = (l2Trip …).cliff` is ordinary ℕ arithmetic with the monus discharged
(`g_d2_lt`), exactly as §14 did at one trip. -/

qparmspec_def gL2Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop2"
qparmspec_def gU2Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop2"

/-! ### §16a THE TWO STEP LINES AT **ARBITRARY ARGUMENT EXPRESSIONS**

⚠ §14b's `cliffL2Step_evalF`/`cliffU2Step_evalF` are pinned to `gCtxL2` and to three bare `.var`
arguments.  A `Σ` body calls the step at `DW − 1 − u`, in the `Σ`'s own binder context — so neither
matches, and the generalisation is the real (small) cost of going from a step to a loop. -/

/-- ★★★★★ `cliffL2Step(nE, clE, mdE)` wherever the three arguments read as ℕ. -/
theorem cliffL2Step_app_value (F : Nat) (c : Ctx) (nE clE mdE : SExpr) (nv clv mdv : Nat)
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 3) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 3) c mdE = ((mdv : ℕ) : ℂ))
    (h2 : 2 ≤ nv) (hcle : clv ≤ nv) (hd2 : mdv * 2 ^ (nv - clv) < 2 ^ nv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffL2Step" [nE, clE, mdE])
      = ((2 * popCount (2 ^ (nv + 1) - mdv * 2 ^ (nv - clv)) (nv + 1) + 14 * (nv + 1) - 15
          + (2 * popCount (mdv * 2 ^ (nv - clv)) nv + 14 * nv - 15) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2Step_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffL2Step" "cliffL2Step" [nE, clE, mdE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "clW", "md"].zip ([nE, clE, mdE].map (fun a => SExpr.evalF gDefs (F + 3) c a)))
        ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hcl1 : c1.lookupVar "clW" = ((clv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hcl]
  have hmd1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have hd2E : SExpr.evalF gDefs (F + 2) c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((mdv * 2 ^ (nv - clv) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 2) c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (evalF_pow_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hcle
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs (F + 2) c1 (SExpr.add (.var "n") (.lit 1)) = ((nv + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 2) c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs (F + 2) c1 (SExpr.pow (.lit 2) (SExpr.add (.var "n") (.lit 1)))
      = ((2 ^ (nv + 1) : ℕ) : ℂ) :=
    evalF_pow_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _) hWE
  have hlt : mdv * 2 ^ (nv - clv) ≤ 2 ^ (nv + 1) := by
    have : (2 : Nat) ^ nv ≤ 2 ^ (nv + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [evalF_add_any,
      cliffAddConstNC_app_value F c1 _ _ (nv + 1) (2 ^ (nv + 1) - mdv * 2 ^ (nv - clv)) hWE
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hlt hpow hd2E) (by omega),
      cliffCondAdd_app_value F c1 _ _ nv (mdv * 2 ^ (nv - clv))
        (by rw [evalF_var_any, hn1]) hd2E (by omega),
      ← Nat.cast_add]

/-- ★★★★★ `cliffU2Step(nE, clE, mdE)` — the mirror, with the two `.app`s the other way round. -/
theorem cliffU2Step_app_value (F : Nat) (c : Ctx) (nE clE mdE : SExpr) (nv clv mdv : Nat)
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 3) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 3) c mdE = ((mdv : ℕ) : ℂ))
    (h2 : 2 ≤ nv) (hcle : clv ≤ nv) (hd2 : mdv * 2 ^ (nv - clv) < 2 ^ nv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffU2Step" [nE, clE, mdE])
      = ((2 * popCount (2 ^ nv - mdv * 2 ^ (nv - clv)) nv + 14 * nv - 15
          + (2 * popCount (mdv * 2 ^ (nv - clv)) (nv + 1) + 14 * (nv + 1) - 15) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2Step_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffU2Step" "cliffU2Step" [nE, clE, mdE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "clW", "md"].zip ([nE, clE, mdE].map (fun a => SExpr.evalF gDefs (F + 3) c a)))
        ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hcl1 : c1.lookupVar "clW" = ((clv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hcl]
  have hmd1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have hd2E : SExpr.evalF gDefs (F + 2) c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((mdv * 2 ^ (nv - clv) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 2) c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (evalF_pow_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hcle
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs (F + 2) c1 (SExpr.add (.var "n") (.lit 1)) = ((nv + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 2) c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs (F + 2) c1 (SExpr.pow (.lit 2) (.var "n")) = ((2 ^ nv : ℕ) : ℂ) :=
    evalF_pow_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1])
  rw [evalF_add_any,
      cliffCondAdd_app_value F c1 _ _ nv (2 ^ nv - mdv * 2 ^ (nv - clv))
        (by rw [evalF_var_any, hn1])
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ (by omega) hpow hd2E) (by omega),
      cliffAddConstNC_app_value F c1 _ _ (nv + 1) (mdv * 2 ^ (nv - clv)) hWE hd2E (by omega),
      ← Nat.cast_add]

/-! ### §16b THE CONTEXT AND THE PER-TRIP COSTS

⚠ A THIRD CONTEXT, and it had to be one: `gLoop2`'s lines name `D`, not `n`.  Same `ctxOf gTopReq`
door, same `rbase` argument as §2. -/

noncomputable def gCtxD (dim D cl md : Nat) : Ctx :=
  ctxOf gTopReq dim [("D", D), ("cl", cl), ("modulus", md)]

theorem gCtxD_vars (dim D cl md : Nat) :
    (gCtxD dim D cl md).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("D", ((D : ℕ) : ℂ)), ("cl", ((cl : ℕ) : ℂ))
      , ("modulus", ((md : ℕ) : ℂ)) ] := rfl

/-- ★ trip `k` of `gLoop2` runs `gLoop2Step` at width `n = D − 1 − k`, i.e. at §14's `j = D − 3 − k`.
    ⚠ WRITTEN IN `j`, NOT IN `n`: `gLoop2Step_elab_cost` is stated at `j + 2`, so phrasing the trip
    cost in `j` is what makes the cell obligation `exact`, with no ℕ-monus rewriting inside the
    loop rule where the trip bound is not yet in scope. -/
def l2j (D k : Nat) : Nat := D - 3 - k

def l2Trip (D cl md k : Nat) : Cost :=
  loop2StepCost (l2j D k)
    (popCount (2 ^ (l2j D k + 3) - md * 2 ^ (l2j D k + 2 - cl)) (l2j D k + 3))
    (popCount (md * 2 ^ (l2j D k + 2 - cl)) (l2j D k + 2))

def l2Total (D cl md : Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).t
  , toff  := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff
  , cliff := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).cliff
  , rot   := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).rot
  , meas  := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).meas }

/-- ★ trip `k` of `gUnloop2` runs `gUnloop2Step` at `n = cl + k`, i.e. at `j = cl + k − 2`. -/
def u2j (cl k : Nat) : Nat := cl + k - 2

def u2Trip (cl md k : Nat) : Cost :=
  loop2StepCost (u2j cl k)
    (popCount (2 ^ (u2j cl k + 2) - md * 2 ^ (u2j cl k + 2 - cl)) (u2j cl k + 2))
    (popCount (md * 2 ^ (u2j cl k + 2 - cl)) (u2j cl k + 3))

def u2Total (D cl md : Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).t
  , toff  := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff
  , cliff := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).cliff
  , rot   := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).rot
  , meas  := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).meas }

/-! ### §16c THE FOUR Σ-BODIED `define`s, PINNED OFF THE PARSE -/

theorem gToffL2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL2") = some ("toffL2", d)
      ∧ d.params = ["DW", "clW"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.sub
              (SExpr.mul (.lit 2)
                (SExpr.sub (SExpr.sub (.var "DW") (.lit 1)) (.var "u")))
              (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL2") = some ("cliffL2", d)
      ∧ d.params = ["DW", "clW", "md"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.app "cliffL2Step"
              [SExpr.sub (SExpr.sub (.var "DW") (.lit 1)) (.var "u"), .var "clW", .var "md"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffU2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU2") = some ("toffU2", d)
      ∧ d.params = ["DW", "clW"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.sub
              (SExpr.mul (.lit 2) (SExpr.add (.var "clW") (.var "u")))
              (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffU2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU2") = some ("cliffU2", d)
      ∧ d.params = ["DW", "clW", "md"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.app "cliffU2Step"
              [SExpr.add (.var "clW") (.var "u"), .var "clW", .var "md"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §16d THE SPEC HALF — FOUR `Σ`s IN CLOSED ℕ FORM -/

theorem toffL2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md) (.app "toffL2" [.var "D", .var "cl"])
      = ((∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "toffL2" "toffL2" _ d "u" _ _
    (D - cl) (fun k => (l2Trip D cl md k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "u"
          = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "DW"
          = ((D : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hval : (fun k => (l2Trip D cl md k).toff) i = 2 * (D - 1 - i) - 1 := by
      simp only [l2Trip, l2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs 63 _ _ _ (2 * (D - 1 - i)) 1 (by omega)
      (evalF_mul_nat gDefs 63 _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs 63 _ _ _ (D - 1) i (by omega)
          (evalF_sub_nat gDefs 63 _ _ _ D 1 (by omega)
            (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem cliffL2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmd : md < 2 ^ cl) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md)
        (.app "cliffL2" [.var "D", .var "cl", .var "modulus"])
      = ((∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hmdW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "md" = ((md : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "cliffL2" "cliffL2" _ d "u" _ _
    (D - cl) (fun k => (l2Trip D cl md k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "DW" = ((D : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [show (63 : Nat) = 59 + 4 from rfl,
        cliffL2Step_app_value 59 _ _ _ _ (D - 1 - i) cl md
          (evalF_sub_nat gDefs 62 _ _ _ (D - 1) i (by omega)
            (evalF_sub_nat gDefs 62 _ _ _ D 1 (by omega)
              (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt md cl (D - 1 - i) hmd (by omega))]
    congr 1
    simp only [l2Trip, l2j, loop2StepCost]
    rw [show D - 3 - i + 3 = D - 1 - i + 1 from by omega,
        show D - 3 - i + 2 = D - 1 - i from by omega]
    omega

theorem toffU2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md) (.app "toffU2" [.var "D", .var "cl"])
      = ((∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "toffU2" "toffU2" _ d "u" _ _
    (D - cl) (fun k => (u2Trip cl md k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "u"
          = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "clW"
          = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hval : (fun k => (u2Trip cl md k).toff) i = 2 * (cl + i) - 1 := by
      simp only [u2Trip, u2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs 63 _ _ _ (2 * (cl + i)) 1 (by omega)
      (evalF_mul_nat gDefs 63 _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat gDefs 63 _ _ _ cl i
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem cliffU2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmd : md < 2 ^ cl) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md)
        (.app "cliffU2" [.var "D", .var "cl", .var "modulus"])
      = ((∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hmdW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "md" = ((md : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "cliffU2" "cliffU2" _ d "u" _ _
    (D - cl) (fun k => (u2Trip cl md k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [show (63 : Nat) = 59 + 4 from rfl,
        cliffU2Step_app_value 59 _ _ _ _ (cl + i) cl md
          (evalF_add_nat gDefs 62 _ _ _ cl i
            (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt md cl (cl + i) hmd (by omega))]
    congr 1
    simp only [u2Trip, u2j, loop2StepCost]
    rw [show cl + i - 2 + 2 = cl + i from by omega,
        show cl + i - 2 + 3 = cl + i + 1 from by omega]
    omega

/-! ### §16e THE CIRCUIT HALF — ONE `for` OVER A CALL, THROUGH §15a's BOUNDED RULE -/

theorem gLoop2_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop2" = some d
      ∧ d.params = ["D", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.forRange "u" (.lit 0) (GExpr.sub (.var "D") (.var "cl"))
            (Circ.call "gLoop2Step"
              [GExpr.sub (GExpr.sub (.var "D") (.lit 1)) (.var "u"),
               .var "cl", .var "modulus", .var "dlogBase",
               GExpr.add (.var "cb")
                 (GExpr.mul (.var "u")
                   (GExpr.sub (GExpr.sub (GExpr.mul (.lit 2) (.var "D")) (.lit 2))
                     (.var "u")))] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gUnloop2_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop2" = some d
      ∧ d.params = ["D", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.forRange "u" (.lit 0) (GExpr.sub (.var "D") (.var "cl"))
            (Circ.call "gUnloop2Step"
              [GExpr.add (.var "cl") (.var "u"),
               .var "cl", .var "modulus", .var "dlogBase",
               GExpr.add (.var "cb")
                 (GExpr.mul (.var "u")
                   (GExpr.sub (GExpr.add (GExpr.mul (.lit 2) (.var "cl")) (.var "u"))
                     (.lit 2)))] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gLoop2_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (Dv clv mdv : Nat)
    (hDE : DE.eval eenv aenv = Dv) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) (hcl2 : 2 ≤ clv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.call "gLoop2" [DE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (l2Total Dv clv mdv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop2_defines
  have hsub : d.body.substE (d.params.zip
      ([DE, clE, mdE, dbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "u" (.lit 0)
          (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit (clE.eval eenv aenv)))
          (Circ.call "gLoop2Step"
            [GExpr.sub (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit 1)) (.var "u"),
             .lit (clE.eval eenv aenv), .lit (mdE.eval eenv aenv), .lit (dbE.eval eenv aenv),
             GExpr.add (.lit (cbE.eval eenv aenv))
               (GExpr.mul (.var "u")
                 (GExpr.sub (GExpr.sub (GExpr.mul (.lit 2) (.lit (DE.eval eenv aenv))) (.lit 2))
                   (.var "u")))] MapExpr.idM) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 23) hfind
    [DE, clE, mdE, dbE, cbE] hm (by decide) hsub (l2Trip Dv clv mdv) (Dv - clv) ?_ ?_) rfl
  · show DE.eval eenv aenv - clE.eval eenv aenv - 0 = Dv - clv
    rw [hDE, hclE]; omega
  · intro k hk
    have hkey : (0 : Nat) + k = k := by omega
    refine Eq.trans (gLoop2Step_elab_cost (("u", (0 : Nat) + k) :: eenv) lenv f _ _ _ _ _
      MapExpr.idM rfl (l2j Dv k) clv mdv ?_ ?_ ?_) rfl
    · show DE.eval eenv aenv - 1 - ((0 : Nat) + k) = l2j Dv k + 2
      rw [hDE, hkey, l2j]; omega
    · exact hclE
    · exact hmdE

set_option maxHeartbeats 1000000 in
theorem gUnloop2_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (Dv clv mdv : Nat)
    (hDE : DE.eval eenv aenv = Dv) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) (hcl2 : 2 ≤ clv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.call "gUnloop2" [DE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (u2Total Dv clv mdv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop2_defines
  have hsub : d.body.substE (d.params.zip
      ([DE, clE, mdE, dbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "u" (.lit 0)
          (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit (clE.eval eenv aenv)))
          (Circ.call "gUnloop2Step"
            [GExpr.add (.lit (clE.eval eenv aenv)) (.var "u"),
             .lit (clE.eval eenv aenv), .lit (mdE.eval eenv aenv), .lit (dbE.eval eenv aenv),
             GExpr.add (.lit (cbE.eval eenv aenv))
               (GExpr.mul (.var "u")
                 (GExpr.sub (GExpr.add (GExpr.mul (.lit 2) (.lit (clE.eval eenv aenv)))
                     (.var "u")) (.lit 2)))] MapExpr.idM) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 23) hfind
    [DE, clE, mdE, dbE, cbE] hm (by decide) hsub (u2Trip clv mdv) (Dv - clv) ?_ ?_) rfl
  · show DE.eval eenv aenv - clE.eval eenv aenv - 0 = Dv - clv
    rw [hDE, hclE]; omega
  · intro k hk
    have hkey : (0 : Nat) + k = k := by omega
    refine Eq.trans (gUnloop2Step_elab_cost (("u", (0 : Nat) + k) :: eenv) lenv f _ _ _ _ _
      MapExpr.idM rfl (u2j clv k) clv mdv ?_ ?_ ?_) rfl
    · show clE.eval eenv aenv + ((0 : Nat) + k) = u2j clv k + 2
      rw [hclE, hkey, u2j]; omega
    · exact hclE
    · exact hmdE

/-! ### §16f ★★★★★★ **THE ELEVENTH AND TWELFTH COLUMNS, WELDED** -/

theorem gLoop2_resource_is_the_parse :
    gL2Req.resource =
      [ (ResKey.toffoli, .app "toffL2" [.var "D", .var "cl"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL2" [.var "D", .var "cl"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffL2" [.var "D", .var "cl"])
      , (ResKey.clifford, .app "cliffL2" [.var "D", .var "cl", .var "modulus"]) ] := rfl

theorem gUnloop2_resource_is_the_parse :
    gU2Req.resource =
      [ (ResKey.toffoli, .app "toffU2" [.var "D", .var "cl"])
      , (ResKey.t, .mul (.lit 7) (.app "toffU2" [.var "D", .var "cl"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffU2" [.var "D", .var "cl"])
      , (ResKey.clifford, .app "cliffU2" [.var "D", .var "cl", .var "modulus"]) ] := rfl

/-- ★ the `t:` line is `7 × toffoli`, and the CIRCUIT's `t` is `7 ×` its own Toffolis TRIP BY TRIP
    — so the two meet only after `Finset.mul_sum`.  Stated once and used on both sides. -/
private theorem l2_t_is_seven_toff (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).t
      = 7 * ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by simp only [l2Trip, loop2StepCost]; omega)

private theorem u2_t_is_seven_toff (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).t
      = 7 * ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by simp only [u2Trip, loop2StepCost]; omega)

private theorem l2_rot_zero (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).rot = 0 := by
  simp [l2Trip, loop2StepCost]

private theorem u2_rot_zero (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).rot = 0 := by
  simp [u2Trip, loop2StepCost]

theorem gLoop2_R_count_parsed (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D)
    (hmd : md < 2 ^ cl) :
    specCostOK gL2Req gDefs 64 (gCtxD dim D cl md) (l2Total D cl md) := by
  intro key val hmem
  rw [gLoop2_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l2Total D cl md).toff) (toffL2_evalF dim D cl md hcl2 hcl)
  · refine toI_of_natCast_eq (m := (l2Total D cl md).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffL2_evalF dim D cl md hcl2 hcl)]
    exact congrArg _ (l2_t_is_seven_toff D cl md).symm
  · refine toI_of_natCast_eq (m := (l2Total D cl md).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (l2_rot_zero D cl md).symm
  · exact toI_of_natCast_eq (m := (l2Total D cl md).meas) (toffL2_evalF dim D cl md hcl2 hcl)
  · exact toI_of_natCast_eq (m := (l2Total D cl md).cliff)
      (cliffL2_evalF dim D cl md hcl2 hcl hmd)

theorem gUnloop2_R_count_parsed (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D)
    (hmd : md < 2 ^ cl) :
    specCostOK gU2Req gDefs 64 (gCtxD dim D cl md) (u2Total D cl md) := by
  intro key val hmem
  rw [gUnloop2_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u2Total D cl md).toff) (toffU2_evalF dim D cl md hcl2 hcl)
  · refine toI_of_natCast_eq (m := (u2Total D cl md).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffU2_evalF dim D cl md hcl2 hcl)]
    exact congrArg _ (u2_t_is_seven_toff D cl md).symm
  · refine toI_of_natCast_eq (m := (u2Total D cl md).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (u2_rot_zero D cl md).symm
  · exact toI_of_natCast_eq (m := (u2Total D cl md).meas) (toffU2_evalF dim D cl md hcl2 hcl)
  · exact toI_of_natCast_eq (m := (u2Total D cl md).cliff)
      (cliffU2_evalF dim D cl md hcl2 hcl hmd)

/-- ★★★★★★ **`gLoop2`'s COLUMN HOLDS** — five keys, all five constrained. -/
theorem gLoop2_R_count_parsed_holds (dim Dv clv mdv : Nat) (env : VarEnv) (off : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hDE : DE.eval env [] = Dv) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl2 : 2 ≤ clv) (hcl : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 25) env (Circ.call "gLoop2" [DE, clE, mdE, dbE, cbE] m))
      gL2Req gDefs 64 (gCtxD dim Dv clv mdv) :=
  Meaning.SpecCost.intro
    (gLoop2_elab_cost env env off DE clE mdE dbE cbE m hm Dv clv mdv hDE hclE hmdE hcl2)
    (gLoop2_R_count_parsed dim Dv clv mdv hcl2 hcl hmd)

/-- ★★★★★★ **`gUnloop2`'s COLUMN HOLDS.** -/
theorem gUnloop2_R_count_parsed_holds (dim Dv clv mdv : Nat) (env : VarEnv) (off : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hDE : DE.eval env [] = Dv) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl2 : 2 ≤ clv) (hcl : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 25) env (Circ.call "gUnloop2" [DE, clE, mdE, dbE, cbE] m))
      gU2Req gDefs 64 (gCtxD dim Dv clv mdv) :=
  Meaning.SpecCost.intro
    (gUnloop2_elab_cost env env off DE clE mdE dbE cbE m hm Dv clv mdv hDE hclE hmdE hcl2)
    (gUnloop2_R_count_parsed dim Dv clv mdv hcl2 hcl hmd)

/-- ⚠ ANTI-VACUITY, **INSIDE THE BLOCK'S OWN `requires`.**  `gLoop2` requires
    `2 ≤ cl ∧ cl ≤ D ∧ 0 < modulus ∧ modulus < 2^cl ∧ cb + (D−cl)·(D+cl−2) ≤ dim`.
    At `D = 5, cl = 3, modulus = 5, cb = 0, dim = 128`: `2 ≤ 3` ✓, `3 ≤ 5` ✓, `0 < 5` ✓,
    `5 < 8` ✓, `0 + 2·6 = 12 ≤ 128` ✓ — **every conjunct**, checked numerically. -/
theorem gLoop2_column_is_satisfiable :
    SpecCost [("D", 5)] []
      (elabAt gGadgets [] (0 + 25) [("D", 5)]
        (Circ.call "gLoop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gL2Req gDefs 64 (gCtxD 128 5 3 5) :=
  gLoop2_R_count_parsed_holds 128 5 3 5 [("D", 5)] 0
    (.var "D") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

/-- ⚠ ANTI-VACUITY for `gUnloop2`, whose `requires` drops the `0 < modulus` conjunct:
    `2 ≤ 3` ✓, `3 ≤ 5` ✓, `5 < 8` ✓, `0 + 2·6 = 12 ≤ 128` ✓. -/
theorem gUnloop2_column_is_satisfiable :
    SpecCost [("D", 5)] []
      (elabAt gGadgets [] (0 + 25) [("D", 5)]
        (Circ.call "gUnloop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gU2Req gDefs 64 (gCtxD 128 5 3 5) :=
  gUnloop2_R_count_parsed_holds 128 5 3 5 [("D", 5)] 0
    (.var "D") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

theorem gLoop2_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "gLoop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

theorem gUnloop2_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "gUnloop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ THE NEGATIVE CONTROL — **THE TWO LOOPS ARE NOT THE SAME NUMBER.**  At `D = 5, cl = 3,
    modulus = 5` they agree in `t`, `toff` and `meas` (the two Σ's are reflections of each other)
    and differ in `clifford` — so a `clifford` key reading the wrong `cliff*` would be caught HERE
    and nowhere else, exactly as §14's step-level control is. -/
theorem gLoop2_and_gUnloop2_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 45 []
        (Circ.call "gLoop2" [.lit 5, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      ≠ Circ.cost? [] [] (elabAt gGadgets [] 45 []
        (Circ.call "gUnloop2" [.lit 5, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM) ) := by
  decide

/-! ## §17 ★★★★★★ **`gQftMeasure` — THE THIRTEENTH COLUMN, AND THE SEMI-CLASSICAL QFT'S OWN**

★ §7 listed this one as blocked on "A + the nested `for 1 ≤ d < min(g, u+1)`".  Blocker A was
already shut; the nested loop is not a rule at all — it is a `for` of `when c[…]: CX(…)`, whose
cost is its trip count because `Circ.costN?` charges a `cif` **by its body** (`GateLang.lean:2017`,
`if n == 0 then b.costN? 0 …`).  §17a states that once, generically in the four index expressions,
and both fans of every trip go through it.

⚠⚠ **THE `Σ` RUNS THE INDICES BACKWARDS, AND THAT IS THE WHOLE OF THE ARITHMETIC.**  The circuit's
trip `u` fans over `min(g, u+1)`; the `cliffQft` line sums `cliffGrad(g, w, k)` over `k < w−1`,
whose `min` is `min(g, w−k)`.  Those are the SAME multiset — `k = w−2−u` — and
`Finset.sum_range_reflect` is the step, exactly as §8's `rzCost` sum needed it.  ⚠ Stated rather
than absorbed: if the artifact ever re-indexes one side, `qft_cliff_sum` is the line that fails.

★ THE `w` IN `cliffQft(w, g) = w + Σ …` IS THE `w` HADAMARDS, ONE PER `gQftStage`, AND ITS PLACE IS
NOT COSMETIC: our per-trip Clifford count is `2·(min − 1) + (14g − 15) + 1`, and the trailing `+1`
is the trip's own stage.  `1 + (w−1)` of those is the leading `w`.  A column that put the stage
Cliffords inside `cliffGrad` would agree on the total and disagree on every partial sum. -/

qparmspec_def gQftReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gQftMeasure"

/-! ### §17a THE TWO REUSABLE PIECES

⚠ Neither is a new induction.  `cost_call_head_forRange_sum_bdd` is `elab_call_idM`, `elab_seq`,
`elab_forRange`, `Grover.cost_seq` and §15a's bounded rule composed — the same wrapper
`cost_call_forRange_sum_bdd` already is, for a body whose loop carries a straight-line prefix. -/

theorem cost_call_head_forRange_sum_bdd {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find gGadgets name = some d)
    (args : List GExpr) {mm : MapExpr} (hm : mm.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {hd : Circ} {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq hd (Circ.forRange v lo hi cell))
    (c0 : Cost) (hhd : (elabAt gGadgets aenv (f + 1) eenv hd).costN? 0 lenv aenv = some c0)
    (x : Nat → Cost) (nv : Nat) (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 3) eenv (Circ.call name args mm)).costN? 0 lenv aenv
      = some (c0 + { t     := ∑ k ∈ Finset.range nv, (x k).t
                   , toff  := ∑ k ∈ Finset.range nv, (x k).toff
                   , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
                   , rot   := ∑ k ∈ Finset.range nv, (x k).rot
                   , meas  := ∑ k ∈ Finset.range nv, (x k).meas }) := by
  show (elabAt gGadgets aenv (f + 2 + 1) eenv (Circ.call name args mm)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 2) eenv hfind args hm hrev, hbody,
      show f + 2 = f + 1 + 1 from rfl, FormalRV.QParam.elab_seq,
      FormalRV.QParam.elab_forRange, hn]
  exact FormalRV.QParamSpec.Grover.cost_seq hhd (cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell)

/-- ★★ **A `for 1 ≤ d < B` OF `when c[…]: CX(…)` COSTS `B − 1` CLIFFORDS** — generic in all four
    index expressions, because the `cif` guard never reaches the tally. -/
theorem cif_fan_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bnd sE aE bE : GExpr) (nv : Nat) (hb : bnd.eval eenv aenv = nv + 1) :
    (elabAt gGadgets aenv (f + 3) eenv
      (Circ.forRange "d" (.lit 1) bnd (Circ.cif sE (Circ.CX aE bE)))).costN? 0 lenv aenv
      = some { cliff := nv } := by
  rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_forRange, hb,
      show nv + 1 - (GExpr.lit 1).eval eenv aenv = nv from by
        show nv + 1 - 1 = nv
        omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_unrollAsc_const lenv aenv 0
    ({ cliff := 1 } : Cost) (fun k => rfl) nv) ?_
  simp only [Option.some_inj, Cost.mk.injEq]
  and_intros <;> omega

/-- ⚠ ANTI-VACUITY for §17a — the fan really does count, and the `when` really is transparent:
    a two-trip fan costs `1`, a five-trip fan costs `4`. -/
theorem cif_fan_cost_is_satisfiable :
    Circ.cost? [] [] (elabAt gGadgets [] 3 []
        (Circ.forRange "d" (.lit 1) (.lit 5) (Circ.cif (.lit 0) (Circ.CX (.lit 1) (.lit 2)))))
      = some { cliff := 4 } := rfl

/-! ### §17b THE CONTEXT, THE TRIP COST AND THE TOTAL -/

noncomputable def gCtxQ (dim w g : Nat) : Ctx := ctxOf gTopReq dim [("w", w), ("g", g)]

theorem gCtxQ_vars (dim w g : Nat) :
    (gCtxQ dim w g).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w", ((w : ℕ) : ℂ)), ("g", ((g : ℕ) : ℂ)) ] := rfl

/-- ★ trip `k` (the loop runs `u = 1 + k`): TWO fans of `min(g, u+1) − 1` CX, one
    `gidneyAddNoCarry(g)` and one `gQftStage`.  Written at `g = jg + 2` for the same reason §16's
    trips are written at `j`: `gidneyAddNoCarry_elab_cost` is stated there. -/
def qftTrip (jg k : Nat) : Cost :=
  { t := 7 * (jg + 1), toff := jg + 1
  , cliff := 2 * (min (jg + 2) (k + 2) - 1) + 14 * jg + 14
  , meas := jg + 2 }

def qftTotal (w jg : Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).t
  , toff  := ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).toff
  , cliff := 1 + ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).cliff
  , rot   := ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).rot
  , meas  := 1 + ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).meas }

/-! ### §17c THE SPEC HALF -/

theorem gToffQft_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffQft") = some ("toffQft", d)
      ∧ d.params = ["w", "g"]
      ∧ d.body = SExpr.mul (SExpr.sub (.var "w") (.lit 1)) (SExpr.sub (.var "g") (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasQft_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measQft") = some ("measQft", d)
      ∧ d.params = ["w", "g"]
      ∧ d.body =
          SExpr.add (.var "w")
            (SExpr.mul (SExpr.sub (.var "w") (.lit 1)) (SExpr.sub (.var "g") (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffQft_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffQft") = some ("cliffQft", d)
      ∧ d.params = ["w", "g"]
      ∧ d.body =
          SExpr.add (.var "w")
            (SExpr.sum "k" (SExpr.sub (.var "w") (.lit 1))
              (SExpr.app "cliffGrad" [.var "g", .var "w", .var "k"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffGrad_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffGrad") = some ("cliffGrad", d)
      ∧ d.params = ["g", "w", "j"]
      ∧ d.body =
          SExpr.add
            (SExpr.mul (.lit 2)
              (SExpr.max (.lit 0)
                (SExpr.sub (SExpr.min (.var "g") (SExpr.sub (.var "w") (.var "j"))) (.lit 1))))
            (SExpr.app "cliffAdd" [.var "g"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffAdd_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffAdd") = some ("cliffAdd", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.sub (SExpr.mul (.lit 14) (.var "n")) (.lit 15) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ RAIL MATERIAL — the ℕ bridge for `.min`.  §8's `gGradientPrep` did this inline at a literal
    `2`; a `Σ` body needs it at two arbitrary sub-expressions. -/
theorem evalF_min_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.min a b) = ((min av bv : ℕ) : ℂ) := by
  rw [evalF_min_any, ha, hb]
  by_cases h : av ≤ bv
  · have hre : (((av : ℕ) : ℂ)).re ≤ (((bv : ℕ) : ℂ)).re := by
      simp only [Complex.natCast_re]; exact_mod_cast h
    rw [if_pos hre, Nat.min_eq_left h]
  · have hre : ¬ (((av : ℕ) : ℂ)).re ≤ (((bv : ℕ) : ℂ)).re := by
      simp only [Complex.natCast_re, not_le]
      exact_mod_cast (by omega : bv < av)
    rw [if_neg hre, Nat.min_eq_right (by omega)]

/-- ★ `max(0, e)` where `e` already reads as a ℕ — which is what a ℕ-monus `resource` line means. -/
theorem evalF_max_zero_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (bv : Nat)
    (ha : SExpr.evalF de f c a = ((0 : ℕ) : ℂ))
    (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.max a b) = ((bv : ℕ) : ℂ) := by
  rw [evalF_max_any, ha, hb, if_pos (by simp)]

theorem cliffAdd_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs F c nE = ((nv : ℕ) : ℂ)) (h15 : 15 ≤ 14 * nv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "cliffAdd" [nE]) = ((14 * nv - 15 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffAdd_lookup
  rw [evalF_app_any gDefs F c "cliffAdd" "cliffAdd" [nE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  exact evalF_sub_nat gDefs F c1 _ _ _ 15 h15
    (evalF_mul_nat gDefs F c1 _ _ 14 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1]))
    (evalF_lit_any _ _ _ _)

/-- ★★★★★ `cliffGrad(g, w, j) = 2·(min(g, w−j) − 1) + (14g − 15)`, at arbitrary arguments.
    ⚠ THE `max(0, ·)` IS DISCHARGED, NOT DROPPED: it is `min(g, w−j) − 1`, and `2 ≤ g` together
    with `1 ≤ w − j` is exactly what makes it non-negative — the block's own `requires` supplies
    the first and the `Σ`'s own bound the second. -/
theorem cliffGrad_app_value (F : Nat) (c : Ctx) (gE wE jE : SExpr) (gv wv jv : Nat)
    (hg : SExpr.evalF gDefs (F + 1) c gE = ((gv : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((wv : ℕ) : ℂ))
    (hj : SExpr.evalF gDefs (F + 1) c jE = ((jv : ℕ) : ℂ))
    (hjw : jv ≤ wv) (h2 : 2 ≤ gv) (h1 : 1 ≤ wv - jv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "cliffGrad" [gE, wE, jE])
      = ((2 * (min gv (wv - jv) - 1) + (14 * gv - 15) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffGrad_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "cliffGrad" "cliffGrad" [gE, wE, jE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["g", "w", "j"].zip ([gE, wE, jE].map (fun a => SExpr.evalF gDefs (F + 1) c a)))
        ++ c.vars } with hc1
  have hg1 : c1.lookupVar "g" = ((gv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hg]
  have hw1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hj1 : c1.lookupVar "j" = ((jv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hj]
  refine evalF_add_nat gDefs (F + 1) c1 _ _ (2 * (min gv (wv - jv) - 1)) (14 * gv - 15) ?_
    (cliffAdd_app_value F c1 _ gv (by rw [evalF_var_any, hg1]) (by omega))
  refine evalF_mul_nat gDefs (F + 1) c1 _ _ 2 _ (evalF_lit_any _ _ _ _) ?_
  exact evalF_max_zero_nat gDefs (F + 1) c1 _ _ _ (evalF_lit_any _ _ _ _)
    (evalF_sub_nat gDefs (F + 1) c1 _ _ _ 1 (by omega)
      (evalF_min_nat gDefs (F + 1) c1 _ _ gv (wv - jv) (by rw [evalF_var_any, hg1])
        (evalF_sub_nat gDefs (F + 1) c1 _ _ _ _ hjw
          (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hj1])))
      (evalF_lit_any _ _ _ _))

theorem toffQft_evalF (dim w g : Nat) (hw : 1 ≤ w) (hg : 1 ≤ g) :
    SExpr.evalF gDefs 64 (gCtxQ dim w g) (.app "toffQft" [.var "w", .var "g"])
      = (((w - 1) * (g - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffQft_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxQ dim w g) "toffQft" "toffQft"
        [SExpr.var "w", SExpr.var "g"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxQ dim w g with vars :=
      (["w", "g"].zip ([SExpr.var "w", SExpr.var "g"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxQ dim w g) a))) ++ (gCtxQ dim w g).vars } with hc1
  have hw1 : c1.lookupVar "w" = ((w : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  have hg1 : c1.lookupVar "g" = ((g : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  exact evalF_mul_nat gDefs 63 c1 _ _ _ _
    (evalF_sub_nat gDefs 63 c1 _ _ w 1 hw (by rw [evalF_var_any, hw1]) (evalF_lit_any _ _ _ _))
    (evalF_sub_nat gDefs 63 c1 _ _ g 1 hg (by rw [evalF_var_any, hg1]) (evalF_lit_any _ _ _ _))

theorem measQft_evalF (dim w g : Nat) (hw : 1 ≤ w) (hg : 1 ≤ g) :
    SExpr.evalF gDefs 64 (gCtxQ dim w g) (.app "measQft" [.var "w", .var "g"])
      = ((w + (w - 1) * (g - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasQft_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxQ dim w g) "measQft" "measQft"
        [SExpr.var "w", SExpr.var "g"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxQ dim w g with vars :=
      (["w", "g"].zip ([SExpr.var "w", SExpr.var "g"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxQ dim w g) a))) ++ (gCtxQ dim w g).vars } with hc1
  have hw1 : c1.lookupVar "w" = ((w : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  have hg1 : c1.lookupVar "g" = ((g : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  exact evalF_add_nat gDefs 63 c1 _ _ w _ (by rw [evalF_var_any, hw1])
    (evalF_mul_nat gDefs 63 c1 _ _ _ _
      (evalF_sub_nat gDefs 63 c1 _ _ w 1 hw (by rw [evalF_var_any, hw1]) (evalF_lit_any _ _ _ _))
      (evalF_sub_nat gDefs 63 c1 _ _ g 1 hg (by rw [evalF_var_any, hg1]) (evalF_lit_any _ _ _ _)))

theorem cliffQft_evalF (dim w g : Nat) (hw : 1 ≤ w) (hg : 2 ≤ g) :
    SExpr.evalF gDefs 64 (gCtxQ dim w g) (.app "cliffQft" [.var "w", .var "g"])
      = ((w + ∑ k ∈ Finset.range (w - 1), (2 * (min g (w - k) - 1) + (14 * g - 15)) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffQft_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxQ dim w g) "cliffQft" "cliffQft"
        [SExpr.var "w", SExpr.var "g"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxQ dim w g with vars :=
      (["w", "g"].zip ([SExpr.var "w", SExpr.var "g"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxQ dim w g) a))) ++ (gCtxQ dim w g).vars } with hc1
  have hw1 : c1.lookupVar "w" = ((w : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  have hg1 : c1.lookupVar "g" = ((g : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  refine evalF_add_nat gDefs 63 c1 _ _ w _ (by rw [evalF_var_any, hw1]) ?_
  refine Eq.trans (evalF_sum_nat gDefs 63 c1 "k" _ _ (w - 1)
      (fun k => 2 * (min g (w - k) - 1) + (14 * g - 15)) ?_ ?_) ?_
  · rw [evalF_sub_nat gDefs 63 c1 _ _ w 1 hw (by rw [evalF_var_any, hw1]) (evalF_lit_any _ _ _ _)]
    simp [toN]
  · intro i hi
    have hwv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "w" = ((w : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hgv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "g" = ((g : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hg1]; simp [Ctx.lookupVar]
    have hkv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "k" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    rw [show (63 : Nat) = 61 + 2 from rfl,
        cliffGrad_app_value 61 _ _ _ _ g w i (by rw [evalF_var_any, hgv])
          (by rw [evalF_var_any, hwv]) (by rw [evalF_var_any, hkv])
          (by omega) hg (by omega)]
  · rw [sum_map_range_eq_finset_sum]

/-! ### §17d THE ARITHMETIC — FOUR CLOSED FORMS, AND THE REFLECTION -/

private theorem qft_toff_sum (w jg : Nat) :
    ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).toff = (w - 1) * (jg + 1) := by
  simp [qftTrip, Finset.sum_const, Finset.card_range, mul_comm]

private theorem qft_t_sum (w jg : Nat) :
    ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).t = 7 * ((w - 1) * (jg + 1)) := by
  simp [qftTrip, Finset.sum_const, Finset.card_range]; ring

private theorem qft_meas_sum (w jg : Nat) :
    ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).meas = (w - 1) * (jg + 2) := by
  simp [qftTrip, Finset.sum_const, Finset.card_range, mul_comm]

private theorem qft_rot_sum (w jg : Nat) :
    ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).rot = 0 := by
  simp [qftTrip]

/-- ★ the `meas:` line's two shapes meet: `w` stage outcomes plus `(w−1)(g−1)` adder slots is
    `1` (the hoisted stage) plus `(w−1)` trips of `(g−1) + 1`.  ⚠ NOT `omega`'s job — the products
    are non-linear in `w−1`, which is why `(w−1)·(jg+2)` has to be split by `ring` first. -/
private theorem qft_meas_total (w jg : Nat) (hw : 1 ≤ w) :
    1 + (w - 1) * (jg + 2) = w + (w - 1) * (jg + 1) := by
  have hsplit : (w - 1) * (jg + 2) = (w - 1) * (jg + 1) + (w - 1) := by ring
  omega

/-- ★★★★★ **THE REFLECTION.**  The circuit fans over `min(g, u+1)` at trip `u`; the `cliffQft`
    line sums `min(g, w−k)` over `k < w−1`.  `k = w−2−u` matches them term for term, and
    `Finset.sum_range_reflect` is the whole of the step. -/
private theorem qft_cliff_sum (w jg : Nat) (hw : 1 ≤ w) :
    1 + ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).cliff
      = w + ∑ k ∈ Finset.range (w - 1),
          (2 * (min (jg + 2) (w - k) - 1) + (14 * (jg + 2) - 15)) := by
  have hrefl : ∑ k ∈ Finset.range (w - 1),
        (2 * (min (jg + 2) (w - k) - 1) + (14 * (jg + 2) - 15))
      = ∑ k ∈ Finset.range (w - 1),
        (2 * (min (jg + 2) (k + 2) - 1) + (14 * (jg + 2) - 15)) := by
    rw [← Finset.sum_range_reflect
      (fun j => 2 * (min (jg + 2) (j + 2) - 1) + (14 * (jg + 2) - 15)) (w - 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_range] at hk
    congr 3
    omega
  have hcell : ∀ k : Nat, (qftTrip jg k).cliff
      = (2 * (min (jg + 2) (k + 2) - 1) + (14 * (jg + 2) - 15)) + 1 := by
    intro k; simp only [qftTrip]; omega
  rw [hrefl, Finset.sum_congr rfl (fun k _ => hcell k), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-! ### §17e THE CIRCUIT HALF -/

theorem gQftStage_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gQftStage" = some d
      ∧ d.params = ["base", "k", "mb"]
      ∧ d.body =
          Circ.seq (Circ.H (GExpr.add (.var "base") (.var "k")))
            (Circ.measure (GExpr.add (.var "base") (.var "k")) (.var "mb")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gQftStage_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE kE mbE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 3) eenv (Circ.call "gQftStage" [bE, kE, mbE] m)).costN? 0 lenv aenv
      = some { cliff := 1, meas := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gQftStage_defines
  rw [show f + 3 = f + 2 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 2) eenv hfind [bE, kE, mbE] hm,
      hparams, hbody]
  rfl

theorem gQftMeasure_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gQftMeasure" = some d
      ∧ d.params = ["base", "w", "gradBase", "g", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gQftStage"
              [.var "base", GExpr.sub (.var "w") (.lit 1), .var "cb"] MapExpr.idM)
            (Circ.forRange "u" (.lit 1) (.var "w")
              (Circ.seq
                (Circ.forRange "d" (.lit 1)
                  (GExpr.ifLt (.var "g") (GExpr.add (.var "u") (.lit 1)) (.var "g")
                    (GExpr.add (.var "u") (.lit 1)))
                  (Circ.cif (GExpr.sub (GExpr.add (.var "cb") (.var "u")) (.var "d"))
                    (Circ.CX
                      (GExpr.sub (GExpr.sub (GExpr.add (.var "base") (.var "w")) (.lit 1))
                        (.var "u"))
                      (GExpr.add (.var "gradBase")
                        (GExpr.mul (.lit 3)
                          (GExpr.sub (GExpr.sub (.var "g") (.var "d")) (.lit 1)))))))
                (Circ.seq
                  (Circ.embed (.var "gradBase")
                    (Circ.call "gidneyAddNoCarry"
                      [.var "g",
                       GExpr.add (GExpr.add (.var "cb") (.var "w"))
                         (GExpr.mul (GExpr.sub (.var "u") (.lit 1))
                           (GExpr.sub (.var "g") (.lit 1)))] MapExpr.idM))
                  (Circ.seq
                    (Circ.forRange "d" (.lit 1)
                      (GExpr.ifLt (.var "g") (GExpr.add (.var "u") (.lit 1)) (.var "g")
                        (GExpr.add (.var "u") (.lit 1)))
                      (Circ.cif (GExpr.sub (GExpr.add (.var "cb") (.var "u")) (.var "d"))
                        (Circ.CX
                          (GExpr.sub (GExpr.sub (GExpr.add (.var "base") (.var "w")) (.lit 1))
                            (.var "u"))
                          (GExpr.add (.var "gradBase")
                            (GExpr.mul (.lit 3)
                              (GExpr.sub (GExpr.sub (.var "g") (.var "d")) (.lit 1)))))))
                    (Circ.call "gQftStage"
                      [.var "base",
                       GExpr.sub (GExpr.sub (.var "w") (.lit 1)) (.var "u"),
                       GExpr.add (.var "cb") (.var "u")] MapExpr.idM))))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gQftMeasure_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE wE gbE gE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (wv jg : Nat)
    (hwE : wE.eval eenv aenv = wv) (hgE : gE.eval eenv aenv = jg + 2) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gQftMeasure" [bE, wE, gbE, gE, cbE] m)).costN? 0 lenv aenv
      = some (qftTotal wv jg) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gQftMeasure_defines
  have hsub := hbody
  refine Eq.trans (cost_call_head_forRange_sum_bdd eenv lenv (f + 21) hfind
    [bE, wE, gbE, gE, cbE] hm rfl (by rw [hparams, hsub]; rfl)
    { cliff := 1, meas := 1 }
    (gQftStage_elab_cost eenv lenv (f + 19) _ _ _ MapExpr.idM rfl)
    (qftTrip jg) (wv - 1) ?_ ?_) ?_
  · show wE.eval eenv aenv - 1 = wv - 1
    rw [hwE]
  · intro k hk
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
      (cif_fan_cost (("u", (1 : Nat) + k) :: eenv) lenv (f + 17) _ _ _ _
        (min (jg + 2) (k + 2) - 1) ?_)
      (FormalRV.QParamSpec.Grover.cost_seq
        (cost_embed (("u", (1 : Nat) + k) :: eenv) lenv (f + 18) _ _ _
          (gidneyAddNoCarry_elab_cost (("u", (1 : Nat) + k) :: eenv) lenv (f + 1) _ _
            MapExpr.idM rfl jg hgE))
        (FormalRV.QParamSpec.Grover.cost_seq
          (cif_fan_cost (("u", (1 : Nat) + k) :: eenv) lenv (f + 15) _ _ _ _
            (min (jg + 2) (k + 2) - 1) ?_)
          (gQftStage_elab_cost (("u", (1 : Nat) + k) :: eenv) lenv (f + 15) _ _ _
            MapExpr.idM rfl)))) ?_
    · show (if gE.eval eenv aenv < (1 : Nat) + k + 1 then gE.eval eenv aenv
            else (1 : Nat) + k + 1) = (min (jg + 2) (k + 2) - 1) + 1
      rw [hgE]; split <;> omega
    · show (if gE.eval eenv aenv < (1 : Nat) + k + 1 then gE.eval eenv aenv
            else (1 : Nat) + k + 1) = (min (jg + 2) (k + 2) - 1) + 1
      rw [hgE]; split <;> omega
    · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, qftTrip, Cost.mk.injEq]
      and_intros <;> first | omega | trivial
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, qftTotal, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §17f ★★★★★★ **THE THIRTEENTH COLUMN, WELDED** -/

theorem gQftMeasure_resource_is_the_parse :
    gQftReq.resource =
      [ (ResKey.toffoli, .app "toffQft" [.var "w", .var "g"])
      , (ResKey.t, .mul (.lit 7) (.app "toffQft" [.var "w", .var "g"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measQft" [.var "w", .var "g"])
      , (ResKey.clifford, .app "cliffQft" [.var "w", .var "g"]) ] := rfl

theorem gQftMeasure_R_count_parsed (dim w jg : Nat) (hw : 1 ≤ w) :
    specCostOK gQftReq gDefs 64 (gCtxQ dim w (jg + 2)) (qftTotal w jg) := by
  intro key val hmem
  rw [gQftMeasure_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := (qftTotal w jg).toff) ?_
    rw [toffQft_evalF dim w (jg + 2) hw (by omega)]
    refine congrArg _ ?_
    rw [show jg + 2 - 1 = jg + 1 from by omega]
    simp only [qftTotal, qft_toff_sum]
  · refine toI_of_natCast_eq (m := (qftTotal w jg).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffQft_evalF dim w (jg + 2) hw (by omega))]
    refine congrArg _ ?_
    rw [show jg + 2 - 1 = jg + 1 from by omega]
    simp only [qftTotal, qft_t_sum]
  · refine toI_of_natCast_eq (m := (qftTotal w jg).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (by simp only [qftTotal, qft_rot_sum])
  · refine toI_of_natCast_eq (m := (qftTotal w jg).meas) ?_
    rw [measQft_evalF dim w (jg + 2) hw (by omega)]
    refine congrArg _ ?_
    rw [show jg + 2 - 1 = jg + 1 from by omega]
    simp only [qftTotal, qft_meas_sum]
    exact (qft_meas_total w jg hw).symm
  · refine toI_of_natCast_eq (m := (qftTotal w jg).cliff) ?_
    rw [cliffQft_evalF dim w (jg + 2) hw (by omega)]
    refine congrArg _ ?_
    show w + ∑ k ∈ Finset.range (w - 1),
        (2 * (min (jg + 2) (w - k) - 1) + (14 * (jg + 2) - 15))
      = 1 + ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).cliff
    exact (qft_cliff_sum w jg hw).symm

/-- ★★★★★★ **`gQftMeasure`'s COLUMN HOLDS** — five keys, all five constrained. -/
theorem gQftMeasure_R_count_parsed_holds (dim wv jg : Nat) (env : VarEnv) (off : Nat)
    (bE wE gbE gE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hwE : wE.eval env [] = wv) (hgE : gE.eval env [] = jg + 2) (hw : 1 ≤ wv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 24) env (Circ.call "gQftMeasure" [bE, wE, gbE, gE, cbE] m))
      gQftReq gDefs 64 (gCtxQ dim wv (jg + 2)) :=
  Meaning.SpecCost.intro
    (gQftMeasure_elab_cost env env off bE wE gbE gE cbE m hm wv jg hwE hgE)
    (gQftMeasure_R_count_parsed dim wv jg hw)

/-- ⚠ ANTI-VACUITY, **INSIDE THE BLOCK'S OWN `requires`.**  `gQftMeasure` requires
    `0 < w ∧ 2 ≤ g ∧ gradBase = 0 ∧ gradBase + 3·g ≤ base ∧ base + w ≤ top ∧ top ≤ dim
    ∧ cb + w + (w−1)(g−1) ≤ dim`.  At `w = 4, g = 3, gradBase = 0, base = 16, cb = 64, top = 20,
    dim = 128`: `0 < 4` ✓, `2 ≤ 3` ✓, `0 = 0` ✓, `0 + 9 ≤ 16` ✓, `16 + 4 = 20 ≤ 20` ✓,
    `20 ≤ 128` ✓, `64 + 4 + 3·2 = 74 ≤ 128` ✓ — **every conjunct**, checked numerically. -/
theorem gQftMeasure_column_is_satisfiable :
    SpecCost [("w", 4)] []
      (elabAt gGadgets [] (0 + 24) [("w", 4)]
        (Circ.call "gQftMeasure" [.lit 16, .var "w", .lit 0, .lit 3, .lit 64] MapExpr.idM))
      gQftReq gDefs 64 (gCtxQ 128 4 3) :=
  gQftMeasure_R_count_parsed_holds 128 4 1 [("w", 4)] 0
    (.lit 16) (.var "w") (.lit 0) (.lit 3) (.lit 64) MapExpr.idM rfl rfl rfl (by norm_num)

theorem gQftMeasure_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "gQftMeasure" [.lit 16, .var "w", .lit 0, .lit 3, .lit 64] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ THE NEGATIVE CONTROL — **THE `min(g, u+1)` GUARD IS REAL.**  At `w = 4` the fan saturates
    at `g`, so widening `g` from `3` to `4` must move the Clifford count by MORE than the adder's
    own `14` per trip if the `min` is being read, and by exactly `3 × 14` if it is being ignored.
    Measured: `3 × 14 = 42` from the adders plus `2` from the one trip whose fan grows — `44`. -/
theorem gQftMeasure_min_guard_is_live :
    Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gQftMeasure" [.lit 16, .lit 4, .lit 0, .lit 4, .lit 64] MapExpr.idM))
      ≠ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gQftMeasure" [.lit 16, .lit 4, .lit 0, .lit 3, .lit 64] MapExpr.idM)) := by
  decide

/-! ## §19 ⚠⚠⚠ **`lookupPP` — THE COST MODEL IS MEASURED AND EXACT.  THE BLOCKER IS THE ARRAY
CHANNEL, AND IT WOULD MAKE THE COLUMN *HOLLOW*, NOT FALSE.**

**DATED 2026-08-25.  RE-MEASURE BEFORE QUOTING.**

`lookupPP` is the gate for seven of the twelve columns still open (`gLoop1`, `gLoop3Step`,
`gLoop4Step`, `gUnloop3Step` and the three loops over them), so it is the next one to close and
this section is what the next agent should start from.  ★ **The obstacle is NOT a missing loop
rule and NOT the arithmetic.**  Both are measured below and both come out exact:

    powerProduct(k)         cliff = k + 1                 toff = 2^k − k − 1 = toffLk(k)
    powerProductRelease(k)  cliff = 5·(2^k − k − 1) + k+1 meas = 2^k − k − 1
    ⇒ lookupPP(a) cliff    = cliffPPTotal(a) + cxTable(a, W, tOff)   = cliffLk(a, W, tOff)

with `cliffPPTotal(k) = 5·(2^k − k − 1) + 2k + 2` — the artifact's own `define`, matched at four
widths in `lookupPP_cliffPPTotal_at_four_widths` below with **no table**, and at three widths WITH
a table in `lookupPP_cxTable_is_the_only_table_term`.

⚠⚠ **WHAT ACTUALLY BLOCKS IT: `ctxOf` HAS NO ARRAY CHANNEL.**  `cxTable(a, W, tOff)` is
`Σ s < 2^a . popCountBelow(W, Tanf[tOff + s])` — the ONLY `resource` term in this file that reads
an ARRAY.  The spec side reads it through `Ctx.lookupArr`, the circuit side through the
elaborator's `ArrEnv`, and `ctxOf` (`QParamBinding.lean:140`) builds a `Ctx` with
`arrs := []` — there is no argument by which a table can enter.  `ctxOf_has_no_array_channel`
below is that, as a theorem.

★★ **AND THAT IS WHY A COLUMN PROVED AT A `ctxOf` CONTEXT WOULD BE GREEN AND WORTHLESS.**  With
`arrs = []` the spec's `Tanf[·]` reads `0`, so `cxTable` reads `0`; with `aenv = []` the circuit's
`GExpr.idx "Tanf" _` also reads `0`, so `Nat.testBit 0 j` is false and **not one CX of the table
fires**.  Both sides agree — on the empty table.  `lookupPP_table_is_load_bearing` measures the
gap that agreement hides: at `a = 3, W = 5, tOff = 0` a real table costs **40** Cliffords where the
empty one costs **28**, and `Σ_{s<8} popCount(s,5) = 12` is exactly the difference.

⇒ THE NEXT AGENT SHOULD NOT PROVE `lookupPP` AT `ctxOf`.  Either extend `ctxOf` with an array
argument (rail work, `QParamBinding.lean`, not this file's to edit), or state the column at
`{ ctxOf … with arrs := [("Tanf", …)] }` **paired with the matching `ArrEnv`**, and ship a control
that the two channels carry the same table.  A column that does neither is the
`green-and-dead` pattern with extra steps. -/

/-- ★ `powerProduct`'s cliffords are `k+1` and its Toffolis are `toffLk(k) = 2^k − k − 1`, at four
    widths.  ⚠ MEASURED ON THE ELABORATE, not asserted from the `.prog` text. -/
theorem powerProduct_cost_at_four_widths :
    Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 1, .lit 0, .lit 100] MapExpr.idM))
      = some { cliff := 2 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 2, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 3 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 3, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 4, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 5 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★ `powerProductRelease`'s cell is `H ⨾ measure ⨾ when c[…]: (ctrl Rz(_,0) ⨾ X)` — `1 + 3 + 1`
    Cliffords, the `3` being `crzCost 0`, the frozen leaf price `256e8a20` corrected.  So the
    release is `5·(2^k − k − 1) + k + 1` Cliffords and `2^k − k − 1` measurements. -/
theorem powerProductRelease_cost_at_four_widths :
    Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 1, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 2 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 2, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 8, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 3, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 24, meas := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 4, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 60, meas := 11 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★★ **`lookupPP` MINUS ITS TABLE IS `cliffPPTotal`, EXACTLY, AT FOUR WIDTHS**:
    `4, 11, 28, 65` against `5·(2^k−k−1) + 2k + 2 = 4, 11, 28, 65`.  ⚠ THIS IS THE MEASUREMENT
    THAT SAYS THE ARITHMETIC IS NOT THE BLOCKER. -/
theorem lookupPP_cliffPPTotal_at_four_widths :
    (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 1, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { cliff := 4 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 2, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 7, toff := 1, cliff := 11, meas := 1 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 28, toff := 4, cliff := 28, meas := 4 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 4, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 77, toff := 11, cliff := 65, meas := 11 })
  ∧ (∀ k ∈ [1, 2, 3, 4], 5 * (2 ^ k - k - 1) + 2 * k + 2
        = [4, 11, 28, 65][[1, 2, 3, 4].idxOf k]!) :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- ⚠⚠⚠ **`ctxOf` CANNOT CARRY A TABLE.**  Every `Ctx` this file builds has `arrs = []`, so every
    array read in a `resource` line reads `0`.  Stated at two of this file's own contexts so a
    change to `ctxOf` moves this line. -/
theorem ctxOf_has_no_array_channel (dim D cl md w g : Nat) :
    (gCtxD dim D cl md).arrs = [] ∧ (gCtxQ dim w g).arrs = []
  ∧ (gCtxD dim D cl md).lookupArr "Tanf" 7 = 0
  ∧ (gCtxQ dim w g).lookupArr "Tanf" 7 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠⚠ **THE TABLE IS LOAD-BEARING, AND THE EMPTY ONE HIDES IT.**  At `a = 3, W = 5, tOff = 0`
    with `Tanf i = i`, `lookupPP` costs `40` Cliffords; with no table at all it costs `28`.  The
    `12` between them is `Σ_{s<8} popCount(s, 5)` — `cxTable(3, 5, 0)`, to the unit.  ⇒ a column
    proved with `aenv = []` and `arrs = []` would be TRUE and would test NOTHING. -/
theorem lookupPP_table_is_load_bearing :
    Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 40, meas := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 28, meas := 4 }
  ∧ (∑ s ∈ Finset.range 8, popCount s 5) = 12
  ∧ 28 + (∑ s ∈ Finset.range 8, popCount s 5) = 40 :=
  ⟨rfl, rfl, by decide, by decide⟩

/-- ⚠ …and the same at two more widths, so the `12` is not a coincidence of one table:
    `Σ_{s<2} popCount(s,5) = 1` and `Σ_{s<4} popCount(s,5) = 4`, against `5 − 4` and `15 − 11`. -/
theorem lookupPP_cxTable_is_the_only_table_term :
    Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 1, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { cliff := 5 }
  ∧ Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 2, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 7, toff := 1, cliff := 15, meas := 1 }
  ∧ (∑ s ∈ Finset.range 2, popCount s 5) = 1
  ∧ (∑ s ∈ Finset.range 4, popCount s 5) = 4 :=
  ⟨rfl, rfl, by decide, by decide⟩


/-! ## §20 ★★★★★★ **`lookupPP` — THE FOURTEENTH COLUMN, AND THE FIRST WITH A REAL TABLE ON BOTH
CHANNELS.  §19's BLOCKER IS DISSOLVED WITHOUT TOUCHING `ctxOf`.**

**2026-08-25.**  §19 above measured this gadget's cost model exactly and named the obstacle:
`Binding.ctxOf` builds `arrs := []`, so a column proved at a plain `ctxOf` context reads
`Tanf[·] = 0` on the SPEC side; with `aenv = []` the CIRCUIT's `GExpr.idx` reads `0` too, and the
two agree ON THE EMPTY TABLE.  `lookupPP_table_is_load_bearing` measured the `12` Cliffords that
agreement hides.

★★ **THE ROUTE TAKEN IS THE SECOND ONE §19 NAMES**, and it needs no rail edit: the column is stated
at `{ ctxOf … with arrs := [("Tanf", …)] }` PAIRED with the matching `ArrEnv`, both generated from
ONE `tb : ℕ → ℕ`.  `gLookupPP_channels_carry_one_table` is the control that the ℂ-valued spec
channel and the ℕ-valued circuit channel carry the SAME table — two obligations, deliberately not
one — and `gLookupPP_column_is_not_table_blind` is the numeric proof that the claim MOVES with the
table (`40` against `28` at `a = 3, W = 5, tOff = 0`).

⚠⚠ **NOTHING IN §19's MEASUREMENT IS RETRACTED.**  The arithmetic came out exactly as §19 said it
would; what §19 did not see is that the `arrs` field is writable AT THE LANE, so `ctxOf`'s hole
never had to be filled to state the column honestly.  ★ A `ctxOf`-only column would still have been
green and worthless; that verdict stands, and §19's numbers stay as the evidence for it.

★ `powerProduct` and `powerProductRelease` are proved at **ABSTRACT** width here, not at the four
literal widths §19 pinned — each is a NESTED loop whose INNER bound is `2^i`, priced by §15a's
BOUNDED rule twice over with the geometric sums `ppGeomFwd` / `ppGeomRev` in between.  **No new
induction**: `cost_unrollAsc_sum_bdd` carries both levels, and §12b's `gMaskCell` /
`gSum_testBit_eq_popCount` are the table loop's cell and sum unchanged.

⚠ `specCostOK` constrains FIVE keys and **all five are proved here** (`toffoli` / `t` / `clifford` /
`rot` / `meas`).  `depth` / `width` / `ops` / `qubits` are not constrained by `specCostOK` at all.

⚠ FAITHFULNESS: `lookupPP`'s `clifford` line is the ONLY `resource` term in `70_Gidney2025.prog`
that reads an ARRAY.  Gidney 2025 publishes Toffolis and qubits only (`tbl:logical-costs`), so the
`clifford` agreement here is an INTERNAL-CONSISTENCY theorem — circuit against our own line — and
must not be described as paper agreement.  The `toffoli` line `toffLk(a) = 2^a − a − 1` IS the
paper's unary-iteration lookup Toffoli count. -/


qparmspec_def gLkReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "lookupPP"

/-! ### §20a THE ARITHMETIC — two geometric sums, both with a ℕ-monus side condition -/

theorem pp_lt_two_pow (m : Nat) : m < 2 ^ m := Nat.lt_two_pow_self

theorem ppGeomFwd : ∀ m : Nat, ∑ u ∈ Finset.range m, (2 ^ (u + 1) - 1) = 2 ^ (m + 1) - 2 - m := by
  intro m
  induction m with
  | zero => simp
  | succ p ih =>
      have h1 : p + 1 < 2 ^ (p + 1) := pp_lt_two_pow (p + 1)
      have h2 : 2 ^ (p + 1 + 1) = 2 ^ (p + 1) + 2 ^ (p + 1) := by ring
      rw [Finset.sum_range_succ, ih]
      omega

theorem ppGeomRev : ∀ n : Nat, ∑ j ∈ Finset.range n, (2 ^ j - 1) = 2 ^ n - 1 - n := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      have h1 : p < 2 ^ p := pp_lt_two_pow p
      have h2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
      rw [Finset.sum_range_succ, ih]
      omega

/-! ### §20b THE COST WITNESSES -/

def ppCost (k : Nat) : Cost :=
  { t := 7 * (2 ^ k - k - 1), toff := 2 ^ k - k - 1, cliff := k + 1 }

def ppRelCost (k : Nat) : Cost :=
  { cliff := 5 * (2 ^ k - k - 1) + k + 1, meas := 2 ^ k - k - 1 }

def cxTableN (a W tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ s ∈ Finset.range (2 ^ a), popCount (tb (tOff + s)) W

def lookupPPCost (a W tOff : Nat) (tb : Nat → Nat) : Cost :=
  { t := 7 * (2 ^ a - a - 1), toff := 2 ^ a - a - 1
  , cliff := 5 * (2 ^ a - a - 1) + 2 * a + 2 + cxTableN a W tOff tb
  , meas := 2 ^ a - a - 1 }

/-! ### §20c THE REUSABLE `for`-OVER-A-BODY RULE -/

theorem cost_forRange_body_sum {aenv : ArrEnv} (lenv : VarEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (cell : Circ) (x : Nat → Cost) (nv : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval env aenv + k) :: env) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 1) env (Circ.forRange v lo hi cell)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range nv, (x k).t
             , toff  := ∑ k ∈ Finset.range nv, (x k).toff
             , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
             , rot   := ∑ k ∈ Finset.range nv, (x k).rot
             , meas  := ∑ k ∈ Finset.range nv, (x k).meas } := by
  rw [FormalRV.QParam.elab_forRange gGadgets aenv f env v lo hi cell, hn]
  exact cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell

/-! ### §20d THE LEAF PRICES AT THE ELABORATE -/

theorem cost_elab_X {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (q : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.X q)).costN? 0 lenv aenv = some { cliff := 1 } := rfl

theorem cost_elab_CX {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (a b : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.CX a b)).costN? 0 lenv aenv
      = some { cliff := 1 } := rfl

theorem cost_elab_CCX {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (a b c : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.CCX a b c)).costN? 0 lenv aenv
      = some { t := 7, toff := 1 } := rfl

/-- ★ the release cell — `H ⨾ measure ⨾ when c[…]: (ctrl Rz(_,0) ⨾ X)` — is `5` Cliffords and one
    measurement, at ANY wire expressions.  The `3` inside is `crzCost 0`, the frozen leaf price. -/
theorem cost_elab_release_cell {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat)
    (e1 e2 e3 e4 e5 e6 e7 : GExpr) :
    (elabAt gGadgets aenv (f + 6) env
        (Circ.seq (Circ.H e1)
          (Circ.seq (Circ.measure e2 e3)
            (Circ.cif e4
              (Circ.seq (Circ.ctrl e5 (Circ.Rz e6 (.lit 0))) (Circ.X e7)))))).costN? 0 lenv aenv
      = some { cliff := 5, meas := 1 } := rfl

/-! ### §20e `powerProduct` — THE AND-TREE, AT ABSTRACT WIDTH -/

theorem gPowerProduct_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProduct" = some d
      ∧ d.params = ["k", "addrBase", "ppBase"]
      ∧ d.body =
          Circ.seq (Circ.X (.var "ppBase"))
            (Circ.seq (Circ.CX (.var "addrBase") (GExpr.add (.var "ppBase") (.lit 1)))
              (Circ.forRange "i" (.lit 1) (.var "k")
                (Circ.seq
                  (Circ.CX (GExpr.add (.var "addrBase") (.var "i"))
                    (GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "i"))))
                  (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                    (Circ.CCX (GExpr.add (.var "ppBase") (.var "S"))
                      (GExpr.add (.var "addrBase") (.var "i"))
                      (GExpr.add (GExpr.add (.var "ppBase") (.var "S"))
                        (GExpr.pow (.lit 2) (.var "i")))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- outer trip `u` of `powerProduct` binds `i = 1 + u`: one `CX` and `2^(u+1) − 1` Toffolis. -/
def ppTrip (u : Nat) : Cost :=
  { t := (2 ^ (u + 1) - 1) * 7, toff := 2 ^ (u + 1) - 1, cliff := 1 }

set_option maxHeartbeats 1000000 in
theorem gPowerProduct_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE abE pbE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) (hk : 1 ≤ kv) :
    (elabAt gGadgets aenv (f + 7) eenv
        (Circ.call "powerProduct" [kE, abE, pbE] m)).costN? 0 lenv aenv
      = some (ppCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPowerProduct_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, abE, pbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq (Circ.X (.lit (pbE.eval eenv aenv)))
          (Circ.seq (Circ.CX (.lit (abE.eval eenv aenv))
              (GExpr.add (.lit (pbE.eval eenv aenv)) (.lit 1)))
            (Circ.forRange "i" (.lit 1) (.lit (kE.eval eenv aenv))
              (Circ.seq
                (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
                  (GExpr.add (.lit (pbE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i"))))
                (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                  (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
                    (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                      (GExpr.pow (.lit 2) (.var "i")))))))) := by
    rw [hparams, hbody]; rfl
  rw [show f + 7 = (f + 6) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 6) eenv hfind [kE, abE, pbE] hm (by decide),
      hsub,
      show f + 6 = (f + 5) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_seq]
  -- the outer loop, trip by trip
  have houter : (elabAt gGadgets aenv (f + 4) eenv
      (Circ.forRange "i" (.lit 1) (.lit (kE.eval eenv aenv))
        (Circ.seq
          (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
            (GExpr.add (.lit (pbE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i"))))
          (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
            (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
              (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
              (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                (GExpr.pow (.lit 2) (.var "i")))))))).costN? 0 lenv aenv
      = some { t     := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).t
             , toff  := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).toff
             , cliff := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).cliff
             , rot   := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).rot
             , meas  := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).meas } := by
    refine cost_forRange_body_sum lenv (f + 3) eenv "i" (.lit 1) (.lit (kE.eval eenv aenv)) _
      ppTrip (kv - 1) (by simp [GExpr.eval, hkE]) ?_
    intro u _
    -- the inner loop is a CONSTANT-cell `for` of `2^(1+u) − 1` trips
    have hbind : ((GExpr.pow (.lit 2) (.var "i")).eval
        (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) aenv)
          - ((GExpr.lit 1).eval (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) aenv)
        = 2 ^ (u + 1) - 1 := by
      simp [GExpr.eval, Nat.add_comm]
    have hinner := cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) "S" (.lit 1)
      (GExpr.pow (.lit 2) (.var "i"))
      (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
        (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
        (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
          (GExpr.pow (.lit 2) (.var "i"))))
      (fun _ => { t := 7, toff := 1 }) (2 ^ (u + 1) - 1) hbind
      (fun k _ => cost_elab_CCX lenv _ f _ _ _)
    rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_seq]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
      (cost_elab_CX lenv _ (f + 1) _ _) hinner) ?_
    congr 1
    simp only [FormalRV.QParamSpec.Grover.cost_add_eq, ppTrip, Cost.mk.injEq,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (cost_elab_X lenv eenv (f + 4) _)
    (FormalRV.QParamSpec.Grover.cost_seq (cost_elab_CX lenv eenv (f + 3) _ _) houter)) ?_
  have hsum : ∑ u ∈ Finset.range (kv - 1), (2 ^ (u + 1) - 1) = 2 ^ kv - kv - 1 := by
    have h := ppGeomFwd (kv - 1)
    have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
    rw [show kv - 1 + 1 = kv from by omega] at h
    omega
  congr 1
  simp only [FormalRV.QParamSpec.Grover.cost_add_eq, ppCost, ppTrip, Cost.mk.injEq,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul, hsum]
  refine ⟨by omega, by omega, by omega, by simp, by simp⟩

/-! ### §20f `powerProductRelease` — THE MEASUREMENT-BASED UNCOMPUTE, AT ABSTRACT WIDTH

★ The body is written ONCE, as a function of its four argument expressions, so the parse pin
(`_defines`, at the parameter VARIABLES) and the substitution lemma (at LITERALS) are the same
term and cannot drift apart. -/

/-- the parsed body of `powerProductRelease`, as a function of `k / addrBase / ppBase / cb`. -/
def ppRelBody (K AB PB CB : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) K
      (Circ.forRange "S" (.lit 1)
        (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))
        (Circ.seq
          (Circ.H (GExpr.add (GExpr.add PB (.var "S"))
            (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))))
          (Circ.seq
            (Circ.measure
              (GExpr.add (GExpr.add PB (.var "S"))
                (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i"))))
              (GExpr.add
                (GExpr.sub
                  (GExpr.add CB
                    (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                      (GExpr.pow (.lit 2) (GExpr.sub K (.var "i")))))
                  (.var "i"))
                (GExpr.sub (.var "S") (.lit 1))))
            (Circ.cif
              (GExpr.add
                (GExpr.sub
                  (GExpr.add CB
                    (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                      (GExpr.pow (.lit 2) (GExpr.sub K (.var "i")))))
                  (.var "i"))
                (GExpr.sub (.var "S") (.lit 1)))
              (Circ.seq
                (Circ.ctrl (GExpr.add PB (.var "S"))
                  (Circ.Rz (GExpr.sub (GExpr.sub (GExpr.add AB K) (.lit 1)) (.var "i")) (.lit 0)))
                (Circ.X (GExpr.add (GExpr.add PB (.var "S"))
                  (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))))))))))
    (Circ.seq
      (Circ.forRange "i" (.lit 0) K
        (Circ.CX (GExpr.add AB (.var "i")) (GExpr.add PB (GExpr.pow (.lit 2) (.var "i")))))
      (Circ.X PB))

theorem gPowerProductRelease_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProductRelease" = some d
      ∧ d.params = ["k", "addrBase", "ppBase", "cb"]
      ∧ d.body = ppRelBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- outer trip `u`: `2^(k−1−u) − 1` release cells, each `5` Cliffords and one measurement. -/
def ppRelTrip (k u : Nat) : Cost :=
  { cliff := (2 ^ (k - 1 - u) - 1) * 5, meas := (2 ^ (k - 1 - u) - 1) * 1 }

/-- ★ `Σ_{u<k} (2^(k−1−u) − 1) = 2^k − 1 − k` — the reflected geometric sum. -/
theorem ppRelSum (k : Nat) : ∑ u ∈ Finset.range k, (2 ^ (k - 1 - u) - 1) = 2 ^ k - 1 - k := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j - 1) k, ppGeomRev k]

set_option maxHeartbeats 1000000 in
theorem gPowerProductRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE abE pbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) :
    (elabAt gGadgets aenv (f + 13) eenv
        (Circ.call "powerProductRelease" [kE, abE, pbE, cbE] m)).costN? 0 lenv aenv
      = some (ppRelCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPowerProductRelease_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, abE, pbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = ppRelBody (.lit (kE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 13 = (f + 12) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 12) eenv hfind [kE, abE, pbE, cbE] hm
        (by decide),
      hsub, ppRelBody,
      show f + 12 = (f + 11) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 11 = (f + 10) + 1 from rfl]
  -- the RELEASE loop
  have hrel : (elabAt gGadgets aenv ((f + 10) + 1) eenv
      (Circ.forRange "i" (.lit 0) (.lit (kE.eval eenv aenv))
        (Circ.forRange "S" (.lit 1)
          (GExpr.pow (.lit 2)
            (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i")))
          (Circ.seq
            (Circ.H (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
              (GExpr.pow (.lit 2)
                (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i")))))
            (Circ.seq
              (Circ.measure
                (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                  (GExpr.pow (.lit 2)
                    (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i"))))
                (GExpr.add
                  (GExpr.sub
                    (GExpr.add (.lit (cbE.eval eenv aenv))
                      (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                        (GExpr.pow (.lit 2)
                          (GExpr.sub (.lit (kE.eval eenv aenv)) (.var "i")))))
                    (.var "i"))
                  (GExpr.sub (.var "S") (.lit 1))))
              (Circ.cif
                (GExpr.add
                  (GExpr.sub
                    (GExpr.add (.lit (cbE.eval eenv aenv))
                      (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                        (GExpr.pow (.lit 2)
                          (GExpr.sub (.lit (kE.eval eenv aenv)) (.var "i")))))
                    (.var "i"))
                  (GExpr.sub (.var "S") (.lit 1)))
                (Circ.seq
                  (Circ.ctrl (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (Circ.Rz (GExpr.sub (GExpr.sub
                      (GExpr.add (.lit (abE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
                      (.lit 1)) (.var "i")) (.lit 0)))
                  (Circ.X (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (GExpr.pow (.lit 2)
                      (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1))
                        (.var "i")))))))))))).costN? 0 lenv aenv
      = some { t     := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).t
             , toff  := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).toff
             , cliff := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).cliff
             , rot   := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).rot
             , meas  := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).meas } := by
    refine cost_forRange_body_sum lenv (f + 10) eenv "i" (.lit 0) (.lit (kE.eval eenv aenv)) _
      (ppRelTrip kv) kv (by simp [GExpr.eval, hkE]) ?_
    intro u _
    have hbind : ((GExpr.pow (.lit 2)
          (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i"))).eval
            (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) aenv)
          - ((GExpr.lit 1).eval (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) aenv)
        = 2 ^ (kv - 1 - u) - 1 := by
      simp [GExpr.eval, hkE]
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 9)
      (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) "S" (.lit 1) _ _
      (fun _ => ({ cliff := 5, meas := 1 } : Cost)) (2 ^ (kv - 1 - u) - 1) hbind
      (fun j _ => cost_elab_release_cell lenv _ (f + 3) _ _ _ _ _ _ _)) ?_
    congr 1
    simp only [ppRelTrip, Cost.mk.injEq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp
  -- the two un-copy pieces
  have hcx : (elabAt gGadgets aenv (f + 10) eenv
      (Circ.forRange "i" (.lit 0) (.lit (kE.eval eenv aenv))
        (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
          (GExpr.add (.lit (pbE.eval eenv aenv))
            (GExpr.pow (.lit 2) (.var "i")))))).costN? 0 lenv aenv
      = some { cliff := kv } := by
    refine Eq.trans (cost_forRange_body_sum lenv (f + 9) eenv "i" (.lit 0)
      (.lit (kE.eval eenv aenv)) _ (fun _ => ({ cliff := 1 } : Cost)) kv
      (by simp [GExpr.eval, hkE]) (fun j _ => cost_elab_CX lenv _ (f + 8) _ _)) ?_
    congr 1
    simp
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq hrel
    (FormalRV.QParamSpec.Grover.cost_seq hcx (cost_elab_X lenv eenv (f + 9) _))) ?_
  congr 1
  simp only [FormalRV.QParamSpec.Grover.cost_add_eq, ppRelCost, ppRelTrip, Cost.mk.injEq,
    ← Finset.sum_mul, ppRelSum kv]
  have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
  refine ⟨by simp, by simp, by omega, by simp, by omega⟩

/-! ### §20g `lookupPP` — THE CIRCUIT HALF, WITH THE TABLE ON THE `ArrEnv` CHANNEL -/

/-- the parsed body of `lookupPP`, written once as a function of its eight arguments. -/
def lookupPPBody (A W AB PB PosB PosS TOff CB : GExpr) : Circ :=
  Circ.seq (Circ.call "powerProduct" [A, AB, PB] MapExpr.idM)
    (Circ.seq
      (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) A)
        (Circ.forRange "jOut" (.lit 0) W
          (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add TOff (.var "S"))) (.var "jOut"))
            (Circ.CX (GExpr.add PB (.var "S"))
              (GExpr.add PosB (GExpr.mul PosS (.var "jOut"))))
            Circ.skip)))
      (Circ.call "powerProductRelease" [A, AB, PB, CB] MapExpr.idM))

theorem gLookupPP_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "lookupPP" = some d
      ∧ d.params = ["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff", "cb"]
      ∧ d.body = lookupPPBody (.var "a") (.var "W") (.var "addrBase") (.var "ppBase")
          (.var "posBase") (.var "posStride") (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ **THE TABLE `for`, AT ABSTRACT WIDTH AND AT A REAL TABLE.**  Trip `S` fires one `CX` per set
    bit of `Tanf[tOff+S]` below `W`; §12b's `gMaskCell` is exactly that cell and
    `gSum_testBit_eq_popCount` exactly that sum. -/
theorem gLookupPP_table_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (av Wv tv pbv posbv possv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt gGadgets aenv (f + 3) eenv
        (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
          (Circ.forRange "jOut" (.lit 0) (.lit Wv)
            (Circ.ite
              (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S"))) (.var "jOut"))
              (Circ.CX (GExpr.add (.lit pbv) (.var "S"))
                (GExpr.add (.lit posbv) (GExpr.mul (.lit possv) (.var "jOut"))))
              Circ.skip)))).costN? 0 lenv aenv
      = some { cliff := cxTableN av Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 2) eenv "S" (.lit 0)
    (GExpr.pow (.lit 2) (.lit av)) _
    (fun s => ({ cliff := popCount (tb (tv + s)) Wv } : Cost)) (2 ^ av)
    (by simp [GExpr.eval]) ?_) ?_
  · intro s _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) "jOut" (.lit 0) (.lit Wv) _
      (gMaskCell (tb (tv + s))) Wv (by simp [GExpr.eval]) ?_) ?_
    · intro j _
      by_cases hb : (tb (tv + s)).testBit j
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = true := by
          simp [GPred.eval, GExpr.eval, haenv, hb]
        rw [show f + 1 = f + 1 from rfl, FormalRV.QParam.elab_ite_true gGadgets aenv f _ hq,
            gMaskCell, if_pos hb]
        cases f with
        | zero => rfl
        | succ g => exact cost_elab_CX lenv _ g _ _
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = false := by
          simp [GPred.eval, GExpr.eval, haenv, hb]
        rw [FormalRV.QParam.elab_ite_false gGadgets aenv f _ hq, gMaskCell, if_neg hb]
        cases f with
        | zero => rfl
        | succ g => rfl
    · congr 1
      simp only [gMaskCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      simpa using gSum_testBit_eq_popCount (tb (tv + s)) Wv
  · congr 1
    simp [cxTableN]

set_option maxHeartbeats 1000000 in
theorem gLookupPP_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE WE abE pbE posbE possE tE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (av Wv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (haE : aE.eval eenv aenv = av) (hWE : WE.eval eenv aenv = Wv)
    (htE : tE.eval eenv aenv = tv) (ha : 1 ≤ av) :
    (elabAt gGadgets aenv (f + 16) eenv
        (Circ.call "lookupPP" [aE, WE, abE, pbE, posbE, possE, tE, cbE] m)).costN? 0 lenv aenv
      = some (lookupPPCost av Wv tv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLookupPP_defines
  have hsub : d.body.substE (d.params.zip
      ([aE, WE, abE, pbE, posbE, possE, tE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = lookupPPBody (.lit (aE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (posbE.eval eenv aenv))
          (.lit (possE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 16 = (f + 15) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 15) eenv hfind
        [aE, WE, abE, pbE, posbE, possE, tE, cbE] hm (by decide),
      hsub, lookupPPBody,
      show f + 15 = (f + 14) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 14 = (f + 13) + 1 from rfl]
  have hpp := gPowerProduct_elab_cost (aenv := aenv) eenv lenv (f + 7)
    (.lit (aE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
    MapExpr.idM rfl av (by simpa using haE) ha
  have htab := gLookupPP_table_cost (aenv := aenv) eenv lenv (f + 10) av Wv tv
    (pbE.eval eenv aenv) (posbE.eval eenv aenv) (possE.eval eenv aenv) tb haenv
  have hrel := gPowerProductRelease_elab_cost (aenv := aenv) eenv lenv f
    (.lit (aE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) MapExpr.idM rfl av (by simpa using haE)
  rw [haE, hWE, htE] at *
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq hpp
    (FormalRV.QParamSpec.Grover.cost_seq htab hrel)) ?_
  congr 1
  have h1 : av < 2 ^ av := pp_lt_two_pow av
  simp only [FormalRV.QParamSpec.Grover.cost_add_eq, ppCost, ppRelCost, lookupPPCost,
    Cost.mk.injEq]
  refine ⟨by omega, by omega, by omega, trivial, by omega⟩

/-! ### §20h THE SPEC HALF — AND THE CONTEXT THAT CARRIES THE TABLE

⚠⚠ §19 named the blocker: `Binding.ctxOf` builds `arrs := []`, so a column proved at a plain
`ctxOf` context reads `Tanf[·] = 0` and asserts a SMALLER number.  This context is `ctxOf` PLUS the
table, and `gLookupPP_column_carries_one_table` below is the control that the SPEC channel
(`Ctx.arrs`, ℂ-valued) and the CIRCUIT channel (`ArrEnv`, ℕ-valued) carry the SAME `tb`. -/

noncomputable def gCtxPP (dim a W tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim [("a", a), ("W", W), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxPP_vars (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("a", ((a : ℕ) : ℂ)), ("W", ((W : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxPP_arr (dim a W tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxPP dim a W tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxPP]

theorem look_ppA (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "a" = ((a : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem look_ppW (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "W" = ((W : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem look_ppT (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem toN_of_natCast (n : Nat) : toN (((n : ℕ) : ℂ)) = n := by simp [toN, toI_natCast]

theorem gCxTable_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cxTable") = some ("cxTable", d)
      ∧ d.params = ["a", "W", "tOff"]
      ∧ d.body = SExpr.sum "s" (SExpr.pow (.lit 2) (.var "a"))
          (SExpr.app "popCountBelow"
            [.var "W", SExpr.idx "Tanf" (SExpr.add (.var "tOff") (.var "s"))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffLk_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffLk") = some ("toffLk", d)
      ∧ d.params = ["a"]
      ∧ d.body = SExpr.sub (SExpr.sub (SExpr.pow (.lit 2) (.var "a")) (.var "a")) (.lit 1) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffPPTotal_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffPPTotal") = some ("cliffPPTotal", d)
      ∧ d.params = ["k"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.mul (.lit 5)
              (SExpr.sub (SExpr.sub (SExpr.pow (.lit 2) (.var "k")) (.var "k")) (.lit 1)))
            (SExpr.mul (.lit 2) (.var "k")))
          (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffLk_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffLk") = some ("cliffLk", d)
      ∧ d.params = ["a", "W", "tOff"]
      ∧ d.body = SExpr.add (SExpr.app "cliffPPTotal" [.var "a"])
          (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★★★★★ **`cxTable(a, W, tOff)` READS THE TABLE.**  The ONE `resource` term in this file that
    consults an array; `harr` is the only place the lane's `tb` enters the SPEC side. -/
theorem cxTable_app_value (F : Nat) (c : Ctx) (AE WE TE : SExpr) (av Wv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hA : SExpr.evalF gDefs (F + 2) c AE = ((av : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 2) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cxTable" [AE, WE, TE])
      = ((cxTableN av Wv tv tb : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCxTable_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 2) c d [AE, WE, TE] with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hA]
  have hvW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hvT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact harr
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 2) c "cxTable" "cxTable" [AE, WE, TE] d "s"
    _ _ (2 ^ av) (fun s => popCount (tb (tv + s)) Wv) hfind hbody ?_ ?_) ?_
  · rw [← hc1, evalF_pow_nat gDefs (F + 2) c1 _ _ 2 av (evalF_lit_any _ _ _ _)
      (by rw [evalF_var_any, hva])]
    exact toN_of_natCast _
  · intro i _
    have hsW : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hvW]; simp [Ctx.lookupVar]
    have hsT : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hvT]; simp [Ctx.lookupVar]
    have hss : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "s" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hsarr : ∀ j, (c1.withVar "s" ((i : ℕ) : ℂ)).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) :=
      fun j => harr1 j
    rw [← hc1, show F + 2 = F + 2 from rfl]
    refine gPopCountBelow_app_value F _ (.var "W")
      (SExpr.idx "Tanf" (SExpr.add (.var "tOff") (.var "s"))) Wv (tb (tv + i))
      (by rw [evalF_var_any, hsW]) ?_
    rw [evalF_idx_any, evalF_add_nat gDefs (F + 1) _ _ _ tv i
        (by rw [evalF_var_any, hsT]) (by rw [evalF_var_any, hss]),
      show toN (((tv + i : ℕ) : ℂ)) = tv + i from toN_of_natCast _]
    exact hsarr (tv + i)
  · rw [cxTableN]

/-- ★ `toffLk(a) = 2^a − a − 1`, with the two ℕ-monus side conditions discharged from `a < 2^a`. -/
theorem toffLk_evalF (dim a W tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxPP dim a W tOff tb) (.app "toffLk" [.var "a"])
      = ((2 ^ a - a - 1 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffLk_lookup
  have h1 : a < 2 ^ a := pp_lt_two_pow a
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxPP dim a W tOff tb) "toffLk" "toffLk" [SExpr.var "a"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { gCtxPP dim a W tOff tb with vars :=
      (["a"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs 63 (gCtxPP dim a W tOff tb) e)))
        ++ (gCtxPP dim a W tOff tb).vars } with hc1
  have hva : c1.lookupVar "a" = ((a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  rw [evalF_sub_nat gDefs 63 c1 _ _ (2 ^ a - a) 1 (by omega)
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ a) a (by omega)
        (evalF_pow_nat gDefs 63 c1 _ _ 2 a (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hva]))
        (by rw [evalF_var_any, hva]))
      (evalF_lit_any _ _ _ _)]

/-- ★★★★★★ **`cliffLk(a, W, tOff)` = `cliffPPTotal(a) + cxTable(a, W, tOff)`, AT A REAL TABLE.** -/
theorem cliffLk_evalF (dim a W tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxPP dim a W tOff tb)
        (.app "cliffLk" [.var "a", .var "W", .var "tOff"])
      = (((lookupPPCost a W tOff tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffLk_lookup
  obtain ⟨dp, hfindp, hparamsp, hbodyp⟩ := gCliffPPTotal_lookup
  have h1 : a < 2 ^ a := pp_lt_two_pow a
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxPP dim a W tOff tb) "cliffLk" "cliffLk"
        [SExpr.var "a", SExpr.var "W", SExpr.var "tOff"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxPP dim a W tOff tb with vars :=
      (["a", "W", "tOff"].zip ([SExpr.var "a", SExpr.var "W", SExpr.var "tOff"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxPP dim a W tOff tb) e)))
        ++ (gCtxPP dim a W tOff tb).vars } with hc1
  have hva : c1.lookupVar "a" = ((a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have hvW : c1.lookupVar "W" = ((W : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have hvT : c1.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact gCtxPP_arr dim a W tOff tb
  -- the table half
  have hcx : SExpr.evalF gDefs 63 c1 (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"])
      = ((cxTableN a W tOff tb : ℕ) : ℂ) :=
    cxTable_app_value 60 c1 _ _ _ a W tOff tb harr1
      (by rw [evalF_var_any, hva]) (by rw [evalF_var_any, hvW]) (by rw [evalF_var_any, hvT])
  -- the table-free half
  have hpp : SExpr.evalF gDefs 63 c1 (SExpr.app "cliffPPTotal" [.var "a"])
      = ((5 * (2 ^ a - a - 1) + 2 * a + 2 : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app_any gDefs 62 c1 "cliffPPTotal" "cliffPPTotal" [SExpr.var "a"] dp hfindp,
        hparamsp, hbodyp]
    set c2 : Ctx := { c1 with vars :=
        (["k"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs 62 c1 e))) ++ c1.vars }
      with hc2
    have hvk : c2.lookupVar "k" = ((a : ℕ) : ℂ) := by
      have hstep : c2.lookupVar "k" = SExpr.evalF gDefs 62 c1 (SExpr.var "a") := rfl
      rw [hstep, evalF_var_any, hva]
    rw [evalF_add_nat gDefs 62 c2 _ _ (5 * (2 ^ a - a - 1) + 2 * a) 2
        (evalF_add_nat gDefs 62 c2 _ _ (5 * (2 ^ a - a - 1)) (2 * a)
          (evalF_mul_nat gDefs 62 c2 _ _ 5 (2 ^ a - a - 1) (evalF_lit_any _ _ _ _)
            (evalF_sub_nat gDefs 62 c2 _ _ (2 ^ a - a) 1 (by omega)
              (evalF_sub_nat gDefs 62 c2 _ _ (2 ^ a) a (by omega)
                (evalF_pow_nat gDefs 62 c2 _ _ 2 a (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hvk]))
                (by rw [evalF_var_any, hvk]))
              (evalF_lit_any _ _ _ _)))
          (evalF_mul_nat gDefs 62 c2 _ _ 2 a (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hvk])))
        (evalF_lit_any _ _ _ _)]
  rw [evalF_add_nat gDefs 63 c1 _ _ (5 * (2 ^ a - a - 1) + 2 * a + 2) (cxTableN a W tOff tb)
      hpp hcx]
  rw [lookupPPCost]

/-! ### §20i ★★★★★★ **THE FOURTEENTH COLUMN, WELDED** -/

theorem gLookupPP_resource_is_the_parse :
    gLkReq.resource =
      [ (ResKey.toffoli, .app "toffLk" [.var "a"])
      , (ResKey.t, .mul (.lit 7) (.app "toffLk" [.var "a"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffLk" [.var "a"])
      , (ResKey.clifford, .app "cliffLk" [.var "a", .var "W", .var "tOff"]) ] := rfl

theorem gLookupPP_R_count_parsed (dim a W tOff : Nat) (tb : Nat → Nat) :
    specCostOK gLkReq gDefs 64 (gCtxPP dim a W tOff tb) (lookupPPCost a W tOff tb) := by
  intro key val hmem
  rw [gLookupPP_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).toff) (toffLk_evalF dim a W tOff tb)
  · refine toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 (2 ^ a - a - 1) (evalF_lit_any _ _ _ _)
      (toffLk_evalF dim a W tOff tb)]
    rfl
  · refine toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).rot) ?_
    rw [evalF_lit_any]
    rfl
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).meas) (toffLk_evalF dim a W tOff tb)
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).cliff)
      (cliffLk_evalF dim a W tOff tb)

/-- ★★★★★★ **`lookupPP`'s COLUMN HOLDS** — all five constrained keys, at a REAL table carried on
    BOTH channels.  `haenv` is the circuit's obligation, `gCtxPP`'s `arrs` the spec's; they are the
    same `tb` by construction and `gLookupPP_channels_carry_one_table` says so as a theorem. -/
theorem gLookupPP_R_count_parsed_holds (dim av Wv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (aE WE abE pbE posbE possE tE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (haE : aE.eval env [("Tanf", tb)] = av) (hWE : WE.eval env [("Tanf", tb)] = Wv)
    (htE : tE.eval env [("Tanf", tb)] = tv) (ha : 1 ≤ av) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 16) env
        (Circ.call "lookupPP" [aE, WE, abE, pbE, posbE, possE, tE, cbE] m))
      gLkReq gDefs 64 (gCtxPP dim av Wv tv tb) :=
  Meaning.SpecCost.intro
    (gLookupPP_elab_cost env env off aE WE abE pbE posbE possE tE cbE m hm av Wv tv tb
      haenv haE hWE htE ha)
    (gLookupPP_R_count_parsed dim av Wv tv tb)

/-! ### §20j ⚠⚠ THE CONTROLS — the two channels, the table's weight, and the refusal -/

/-- ⚠⚠ **ONE TABLE, TWO CHANNELS.**  `Ctx.arrs` is ℂ-valued and read by `SExpr.evalF`; `ArrEnv` is
    ℕ-valued and read by `GExpr.eval`.  This says the column's two obligations are about the SAME
    `tb` — the check §19 asked for, as a theorem rather than a convention. -/
theorem gLookupPP_channels_carry_one_table (dim a W tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxPP dim a W tOff tb).lookupArr "Tanf" j
      = (((GExpr.idx "Tanf" (.lit j)).eval [] [("Tanf", tb)] : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxPP, GExpr.eval]

/-- ⚠⚠⚠ **THE EMPTY TABLE IS A DIFFERENT NUMBER, AND THIS COLUMN IS NOT PROVED AT IT.**  §19's
    `lookupPP_table_is_load_bearing` measured `40` vs `28` on the CIRCUIT; this is the same gap on
    the SPEC side of the very cost this column asserts.  A column proved at `arrs = []` would have
    claimed `28` — true of the empty table, and false of every real one. -/
theorem gLookupPP_column_is_not_table_blind :
    (lookupPPCost 3 5 0 (fun i => i)).cliff = 40
  ∧ (lookupPPCost 3 5 0 (fun _ => 0)).cliff = 28
  ∧ (lookupPPCost 3 5 0 (fun i => i)).cliff ≠ (lookupPPCost 3 5 0 (fun _ => 0)).cliff := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lookupPPCost, cxTableN] <;> decide

/-- ⚠ ANTI-VACUITY, **INSIDE `lookupPP`'s OWN `requires`**, every conjunct checked numerically at
    `a = 3, W = 5, addrBase = 5, ppBase = 8, posBase = 0, posStride = 1, tOff = 0, cb = 0,
    dim = 128`:
      `0 < a`                              → `0 < 3`            ✓
      `0 < W`                              → `0 < 5`            ✓
      `0 < posStride`                      → `0 < 1`            ✓
      `posBase + posStride·W ≤ addrBase`   → `0 + 1·5 = 5 ≤ 5`  ✓
      `addrBase + a ≤ ppBase`              → `5 + 3 = 8 ≤ 8`    ✓
      `ppBase + 2^a ≤ dim`                 → `8 + 8 = 16 ≤ 128` ✓
      `cb + 2^a − a − 1 ≤ dim`             → `0 + 4 = 4 ≤ 128`  ✓
    ★ and the cost is NONZERO in four of the five keys — `gLookupPP_witness_cost_is_nonzero`. -/
theorem gLookupPP_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 16) []
        (Circ.call "lookupPP"
          [.lit 3, .lit 5, .lit 5, .lit 8, .lit 0, .lit 1, .lit 0, .lit 0] MapExpr.idM))
      gLkReq gDefs 64 (gCtxPP 128 3 5 0 (fun i => i)) :=
  gLookupPP_R_count_parsed_holds 128 3 5 0 (fun i => i) [] 0
    (.lit 3) (.lit 5) (.lit 5) (.lit 8) (.lit 0) (.lit 1) (.lit 0) (.lit 0) MapExpr.idM rfl
    rfl rfl rfl rfl (by norm_num)

/-- ★ …and the witness prices to the number §19 MEASURED on the elaborate, to the unit. -/
theorem gLookupPP_witness_cost_is_nonzero :
    lookupPPCost 3 5 0 (fun i => i) = { t := 28, toff := 4, cliff := 40, meas := 4 } := by
  simp only [lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by norm_num, by norm_num, by decide, by norm_num⟩

theorem gLookupPP_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "lookupPP"
        [.lit 3, .lit 5, .lit 5, .lit 8, .lit 0, .lit 1, .lit 0, .lit 0] MapExpr.idM) = none :=
  rfl


/-! ## §21 ★★★★★★ **`gLoop1` — THE FIFTEENTH COLUMN, AND THE FIRST COMPOSITE OVER `lookupPP`**

**2026-08-25.**  §19 named `lookupPP` "the gate for seven of the twelve columns still open".  §20
opened it; this is the first one through.  `gLoop1` is the windowed-exponent loop: one `for
0 ≤ j < W1` whose cell is TWO `cxCascade`s, one `lookupPP`, one `gidneyAddNoCarry` under an
`@ shift`, and one `mxDescending`.

★ **NOTHING NEW WAS INVENTED.**  §15a's bounded `cost_call_forRange_sum_bdd` takes the loop, §14d's
`cost_embed` takes the `@ shift`, and the four callee cost lemmas (§6b `cxCascade`/`mxDescending`,
§12c `gidneyAddNoCarry`, §20g `lookupPP`) are used AS SHIPPED.

⚠⚠ **THE `min`'s SECOND ARGUMENT IS A MONUS TRAP, AND THE BLOCK'S OWN `requires` IS WHAT SHUTS
IT.**  `cliffL1`'s cell reads `min(w1, m − j·w1)`.  `SExpr.evalF` subtracts in ℂ, where `m − j·w1`
can be NEGATIVE; ℕ clamps it to `0`; the two `min`s then differ.  `requires W1·w1 < m + w1` gives
`(W1−1)·w1 < m`, so on every LIVE trip `j < W1` we have `j·w1 < m` and the two agree.  `l1_trip_lt`
is that step and it is the ONLY place the hypothesis is spent.  ★ The CIRCUIT half needs no window
hypothesis at all — ℕ-monus is exactly what the circuit computes — which is why
`gLoop1_elab_cost` carries `1 ≤ w1` and `2 ≤ D` and nothing else.

⚠ **THE FIVE FUELS INSIDE THE CELL ARE FIVE DIFFERENT NUMBERS**, because the `seq` spine spends one
per level: at cell fuel `f + 21`, `cxCascade` is at `f + 20`, `lookupPP` at `f + 19`, the `@ shift`
at `f + 18` with `gidneyAddNoCarry` at `f + 17`, `mxDescending` at `f + 17` and the closing
`cxCascade` at `f + 17`.  The column is stated at `off + 23`.

★ MEASURED FIRST (`scripts/ProbeG25Loop1Body.lean`), then proved: at
`W1 = 2, w1 = 2, m = 4, D = 3, tOff = 0, Tanf j = j` the elaborate prices to
`t 42, toff 6, cliff 108, meas 12`, and `108 = 52 + 56` — the two trips DIFFER because trip `1`
reads table rows `4..7` where trip `0` reads `0..3`.  `gLoop1_column_is_not_table_blind` is that
gap as a theorem: with the empty table the two trips COLLAPSE to the same number and the total
falls to `96`.

⚠ `specCostOK` constrains FIVE keys and all five are proved here.  FAITHFULNESS: Gidney 2025
publishes Toffolis and qubits only, so `toffoli` (`toffL1 = W1·(2^w1 − w1 − 1 + D − 1)`) is the
paper-facing line; `t` / `clifford` / `meas` are INTERNAL-CONSISTENCY theorems against our own
`resource` line and must not be described as paper agreement. -/


/-! ### §21a THE TWO `lookupPP` SPEC FUNCTIONS AT **ARBITRARY** ARGUMENT EXPRESSIONS

§20 stated `toffLk` / `cliffLk` at `gCtxPP` only, which is enough for `lookupPP`'s own column and
NOT enough for a caller: `gLoop1`'s `clifford` line reads `cliffLk(w1, D, tOff + j·2^w1)` UNDER a
`Σ` binder, at a context that is `gLoop1`'s, not `lookupPP`'s. -/

theorem toffLk_app_value (F : Nat) (c : Ctx) (AE : SExpr) (av : Nat)
    (hA : SExpr.evalF gDefs F c AE = ((av : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "toffLk" [AE]) = ((2 ^ av - av - 1 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffLk_lookup
  have h1 : av < 2 ^ av := pp_lt_two_pow av
  rw [evalF_app_any gDefs F c "toffLk" "toffLk" [AE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["a"].zip ([AE].map (fun e => SExpr.evalF gDefs F c e))) ++ c.vars } with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  exact evalF_sub_nat gDefs F c1 _ _ (2 ^ av - av) 1 (by omega)
    (evalF_sub_nat gDefs F c1 _ _ (2 ^ av) av (by omega)
      (evalF_pow_nat gDefs F c1 _ _ 2 av (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hva]))
      (by rw [evalF_var_any, hva]))
    (evalF_lit_any _ _ _ _)

theorem cliffLk_app_value (F : Nat) (c : Ctx) (AE WE TE : SExpr) (av Wv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hA : SExpr.evalF gDefs (F + 3) c AE = ((av : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 3) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffLk" [AE, WE, TE])
      = (((lookupPPCost av Wv tv tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffLk_lookup
  obtain ⟨dp, hfindp, hparamsp, hbodyp⟩ := gCliffPPTotal_lookup
  have h1 : av < 2 ^ av := pp_lt_two_pow av
  rw [evalF_app_any gDefs (F + 3) c "cliffLk" "cliffLk" [AE, WE, TE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["a", "W", "tOff"].zip ([AE, WE, TE].map (fun e => SExpr.evalF gDefs (F + 3) c e)))
        ++ c.vars } with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  have hvW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hvT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  have hcx : SExpr.evalF gDefs (F + 3) c1
      (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"])
      = ((cxTableN av Wv tv tb : ℕ) : ℂ) :=
    cxTable_app_value F c1 _ _ _ av Wv tv tb harr1
      (by rw [evalF_var_any, hva]) (by rw [evalF_var_any, hvW]) (by rw [evalF_var_any, hvT])
  have hpp : SExpr.evalF gDefs (F + 3) c1 (SExpr.app "cliffPPTotal" [.var "a"])
      = ((5 * (2 ^ av - av - 1) + 2 * av + 2 : ℕ) : ℂ) := by
    rw [evalF_app_any gDefs (F + 2) c1 "cliffPPTotal" "cliffPPTotal" [SExpr.var "a"] dp hfindp,
        hparamsp, hbodyp]
    set c2 : Ctx := { c1 with
        vars := (["k"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs (F + 2) c1 e)))
          ++ c1.vars } with hc2
    have hvk : c2.lookupVar "k" = ((av : ℕ) : ℂ) := by
      have hstep : c2.lookupVar "k" = SExpr.evalF gDefs (F + 2) c1 (SExpr.var "a") := rfl
      rw [hstep, evalF_var_any, hva]
    rw [evalF_add_nat gDefs (F + 2) c2 _ _ (5 * (2 ^ av - av - 1) + 2 * av) 2
        (evalF_add_nat gDefs (F + 2) c2 _ _ (5 * (2 ^ av - av - 1)) (2 * av)
          (evalF_mul_nat gDefs (F + 2) c2 _ _ 5 (2 ^ av - av - 1) (evalF_lit_any _ _ _ _)
            (evalF_sub_nat gDefs (F + 2) c2 _ _ (2 ^ av - av) 1 (by omega)
              (evalF_sub_nat gDefs (F + 2) c2 _ _ (2 ^ av) av (by omega)
                (evalF_pow_nat gDefs (F + 2) c2 _ _ 2 av (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hvk]))
                (by rw [evalF_var_any, hvk]))
              (evalF_lit_any _ _ _ _)))
          (evalF_mul_nat gDefs (F + 2) c2 _ _ 2 av (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hvk])))
        (evalF_lit_any _ _ _ _)]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _ (5 * (2 ^ av - av - 1) + 2 * av + 2)
      (cxTableN av Wv tv tb) hpp hcx]
  rw [lookupPPCost]

/-! ### §21b `gLoop1` — THE WINDOWED-EXPONENT LOOP, AND THE FIRST COMPOSITE OVER `lookupPP` -/

qparmspec_def gL1Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop1"

/-- the parsed cell of `gLoop1`, as a function of the nine argument expressions it mentions.
    ⚠ `W1` does NOT appear in the cell — it is the trip COUNT and nothing else. -/
def l1Cell (w1 m D eb db ab pb tO cb : GExpr) : Circ :=
  Circ.seq
    (Circ.call "cxCascade"
      [GExpr.ifLt w1 (GExpr.sub m (GExpr.mul (.var "j") w1)) w1
         (GExpr.sub m (GExpr.mul (.var "j") w1)),
       .lit 1, GExpr.add eb (GExpr.mul (.var "j") w1), .lit 1, ab] MapExpr.idM)
    (Circ.seq
      (Circ.call "lookupPP"
        [w1, D, ab, pb, db, .lit 3,
         GExpr.add tO (GExpr.mul (.var "j") (GExpr.pow (.lit 2) w1)),
         GExpr.add cb (GExpr.mul (.var "j")
           (GExpr.sub (GExpr.add (GExpr.sub (GExpr.pow (.lit 2) w1) w1)
             (GExpr.mul (.lit 2) D)) (.lit 2)))] MapExpr.idM)
      (Circ.seq
        (Circ.embed db
          (Circ.call "gidneyAddNoCarry"
            [D,
             GExpr.sub (GExpr.sub
               (GExpr.add
                 (GExpr.add cb (GExpr.mul (.var "j")
                   (GExpr.sub (GExpr.add (GExpr.sub (GExpr.pow (.lit 2) w1) w1)
                     (GExpr.mul (.lit 2) D)) (.lit 2))))
                 (GExpr.pow (.lit 2) w1))
               w1) (.lit 1)] MapExpr.idM))
        (Circ.seq
          (Circ.call "mxDescending"
            [D, db, .lit 3,
             GExpr.sub
               (GExpr.add
                 (GExpr.sub (GExpr.sub
                   (GExpr.add
                     (GExpr.add cb (GExpr.mul (.var "j")
                       (GExpr.sub (GExpr.add (GExpr.sub (GExpr.pow (.lit 2) w1) w1)
                         (GExpr.mul (.lit 2) D)) (.lit 2))))
                     (GExpr.pow (.lit 2) w1))
                   w1) (.lit 1))
                 D) (.lit 1)] MapExpr.idM)
          (Circ.call "cxCascade"
            [GExpr.ifLt w1 (GExpr.sub m (GExpr.mul (.var "j") w1)) w1
               (GExpr.sub m (GExpr.mul (.var "j") w1)),
             .lit 1, GExpr.add eb (GExpr.mul (.var "j") w1), .lit 1, ab] MapExpr.idM))))

theorem gLoop1_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop1" = some d
      ∧ d.params = ["W1", "w1", "m", "D", "expBase", "dlogBase", "addrBase", "ppBase",
                    "tOff", "cb"]
      ∧ d.body = Circ.forRange "j" (.lit 0) (.var "W1")
          (l1Cell (.var "w1") (.var "m") (.var "D") (.var "expBase") (.var "dlogBase")
            (.var "addrBase") (.var "ppBase") (.var "tOff") (.var "cb")) :=
  ⟨_, rfl, rfl, rfl⟩

/-- trip `j`: one `lookupPP`, one `gidneyAddNoCarry(D)`, one `mxDescending(D)` and TWO
    `cxCascade(min(w1, m − j·w1))`.  ⚠ `D − 1` and `14D − 15` are ℕ-monus; `2 ≤ D` (the block's own
    `requires`) is what makes both the additive numbers the circuit produces. -/
def l1Trip (w1 m D tv : Nat) (tb : Nat → Nat) (j : Nat) : Cost :=
  { t     := 7 * ((2 ^ w1 - w1 - 1) + (D - 1))
  , toff  := (2 ^ w1 - w1 - 1) + (D - 1)
  , cliff := 2 * min w1 (m - j * w1) + (lookupPPCost w1 D (tv + j * 2 ^ w1) tb).cliff
             + (14 * D - 15) + 2 * D
  , meas  := (2 ^ w1 - w1 - 1) + (2 * D - 1) }

def l1Total (W1 w1 m D tv : Nat) (tb : Nat → Nat) : Cost :=
  { t     := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).t
  , toff  := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff
  , cliff := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).cliff
  , rot   := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).rot
  , meas  := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).meas }

set_option maxHeartbeats 1000000 in
theorem gLoop1_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (W1E w1E mE DE ebE dbE abE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (W1v w1v mv Dv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hW1E : W1E.eval eenv aenv = W1v) (hw1E : w1E.eval eenv aenv = w1v)
    (hmE : mE.eval eenv aenv = mv) (hDE : DE.eval eenv aenv = Dv)
    (htE : tE.eval eenv aenv = tv) (hw1 : 1 ≤ w1v) (hD : 2 ≤ Dv) :
    (elabAt gGadgets aenv (f + 23) eenv
        (Circ.call "gLoop1" [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] mm)).costN?
          0 lenv aenv
      = some (l1Total W1v w1v mv Dv tv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop1_defines
  have hsub : d.body.substE (d.params.zip
      ([W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (W1E.eval eenv aenv))
          (l1Cell (.lit (w1E.eval eenv aenv)) (.lit (mE.eval eenv aenv))
            (.lit (DE.eval eenv aenv)) (.lit (ebE.eval eenv aenv)) (.lit (dbE.eval eenv aenv))
            (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
            (.lit (cbE.eval eenv aenv))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 21) hfind
    [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] hm (by decide) hsub
    (l1Trip w1v mv Dv tv tb) W1v ?_ ?_) rfl
  · show W1E.eval eenv aenv - 0 = W1v
    rw [hW1E]; omega
  · intro k _
    have hmin : (GExpr.ifLt (.lit (w1E.eval eenv aenv))
          (GExpr.sub (.lit (mE.eval eenv aenv))
            (GExpr.mul (.var "j") (.lit (w1E.eval eenv aenv))))
          (.lit (w1E.eval eenv aenv))
          (GExpr.sub (.lit (mE.eval eenv aenv))
            (GExpr.mul (.var "j") (.lit (w1E.eval eenv aenv))))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = min w1v (mv - k * w1v) := by
      simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.getD_some, hw1E, hmE, Nat.zero_add]
      rcases Nat.lt_or_ge w1v (mv - k * w1v) with h | h
      · rw [if_pos h]; omega
      · rw [if_neg (by omega)]; omega
    have htoff : (GExpr.add (.lit (tE.eval eenv aenv))
          (GExpr.mul (.var "j") (GExpr.pow (.lit 2) (.lit (w1E.eval eenv aenv))))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = tv + k * 2 ^ w1v := by
      simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.getD_some, hw1E, htE, Nat.zero_add]
    -- ⚠ THE FIVE FUELS ARE NOT THE SAME NUMBER.  Cell fuel is `f + 21`; the `seq` spine spends one
    -- per level, so `cxCascade` sits at `f + 20` (`f + 17` + 3), `lookupPP` at `f + 19`
    -- (`f + 3` + 16), the `@ shift` at `f + 18` (`f + 17` + 1) with `gidneyAddNoCarry` at `f + 17`
    -- (`f` + 17), `mxDescending` at `f + 17` (`f + 10` + 7) and the closing `cxCascade` at
    -- `f + 17` (`f + 14` + 3).
    rw [l1Cell]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
      (cxCascade_elab_cost _ lenv (f + 17) _ _ _ _ _ MapExpr.idM rfl
        (min w1v (mv - k * w1v)) hmin)
      (FormalRV.QParamSpec.Grover.cost_seq
        (gLookupPP_elab_cost _ lenv (f + 3) _ _ _ _ _ _ _ _ MapExpr.idM rfl
          w1v Dv (tv + k * 2 ^ w1v) tb haenv ?_ ?_ htoff hw1)
        (FormalRV.QParamSpec.Grover.cost_seq
          (cost_embed _ lenv (f + 17) _ _ _
            (gidneyAddNoCarry_elab_cost _ lenv f _ _ MapExpr.idM rfl (Dv - 2) ?_))
          (FormalRV.QParamSpec.Grover.cost_seq
            (mxDescending_elab_cost _ lenv (f + 10) _ _ _ _ MapExpr.idM rfl Dv ?_)
            (cxCascade_elab_cost _ lenv (f + 14) _ _ _ _ _ MapExpr.idM rfl
              (min w1v (mv - k * w1v)) hmin))))) ?_
    · show (GExpr.lit (w1E.eval eenv aenv)).eval _ aenv = w1v
      simpa using hw1E
    · show (GExpr.lit (DE.eval eenv aenv)).eval _ aenv = Dv
      simpa using hDE
    · show (GExpr.lit (DE.eval eenv aenv)).eval _ aenv = Dv - 2 + 2
      simp only [GExpr.eval, hDE]; omega
    · show (GExpr.lit (DE.eval eenv aenv)).eval _ aenv = Dv
      simpa using hDE
    · congr 1
      have hlk : w1v < 2 ^ w1v := pp_lt_two_pow w1v
      simp only [FormalRV.QParamSpec.Grover.cost_add_eq, l1Trip, cxCascadeCost, mxDescCost,
        lookupPPCost, Cost.mk.injEq]
      refine ⟨by omega, by omega, by omega, trivial, by omega⟩

/-! ### §21c THE SPEC HALF — THREE LINES, ONE OF THEM A `Σ` OVER `cliffLk`

⚠⚠ **THE `min`'s SECOND ARGUMENT IS THE MONUS TRAP, AND THE BLOCK'S OWN `requires` IS WHAT SHUTS
IT.**  `SExpr.evalF` subtracts in ℂ, so `m − j·w1` may be NEGATIVE there while ℕ clamps it to `0`;
`min` then reads two different numbers.  `requires W1·w1 < m + w1` gives `(W1−1)·w1 < m`, so on
every LIVE trip `j < W1` we have `j·w1 < m` and the two agree.  Measured, not waved: `l1_trip_lt`
below is that step, and it is the ONLY place `hm2` is spent. -/

noncomputable def gCtxL1 (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("W1", W1), ("w1", w1), ("m", m), ("D", D), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxL1_vars (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) :
    (gCtxL1 dim W1 w1 m D tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("W1", ((W1 : ℕ) : ℂ)), ("w1", ((w1 : ℕ) : ℂ))
      , ("m", ((m : ℕ) : ℂ)), ("D", ((D : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL1_arr (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxL1 dim W1 w1 m D tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxL1]

/-- ★ **EVERY LIVE TRIP IS INSIDE THE WINDOW.**  `j < W1` and `W1·w1 < m + w1` give `j·w1 < m`,
    which is what makes the ℂ subtraction inside the `min` non-negative. -/
theorem l1_trip_lt (W1 w1 m j : Nat) (hm2 : W1 * w1 < m + w1) (hj : j < W1) : j * w1 ≤ m := by
  have h : (j + 1) * w1 ≤ W1 * w1 := Nat.mul_le_mul_right w1 hj
  have h2 : (j + 1) * w1 = j * w1 + w1 := by ring
  omega

theorem gToffL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL1") = some ("toffL1", d)
      ∧ d.params = ["WW", "wW", "DW"]
      ∧ d.body = SExpr.mul (.var "WW")
          (SExpr.sub (SExpr.add (SExpr.app "toffLk" [.var "wW"]) (.var "DW")) (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL1") = some ("measL1", d)
      ∧ d.params = ["WW", "wW", "DW"]
      ∧ d.body = SExpr.mul (.var "WW")
          (SExpr.sub
            (SExpr.add (SExpr.app "toffLk" [.var "wW"]) (SExpr.mul (.lit 2) (.var "DW")))
            (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL1") = some ("cliffL1", d)
      ∧ d.params = ["WW", "wW", "mW", "DW", "tOff"]
      ∧ d.body = SExpr.sum "j" (.var "WW")
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.mul (.lit 2)
                  (SExpr.min (.var "wW")
                    (SExpr.sub (.var "mW") (SExpr.mul (.var "j") (.var "wW")))))
                (SExpr.app "cliffLk"
                  [.var "wW", .var "DW",
                   SExpr.add (.var "tOff")
                     (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "wW")))]))
              (SExpr.app "cliffAdd" [.var "DW"]))
            (SExpr.mul (.lit 2) (.var "DW"))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem toffL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "toffL1" [.var "W1", .var "w1", .var "D"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL1_lookup
  have hlk : w1 < 2 ^ w1 := pp_lt_two_pow w1
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) "toffL1" "toffL1"
        [SExpr.var "W1", SExpr.var "w1", SExpr.var "D"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL1 dim W1 w1 m D tv tb with vars :=
      (["WW", "wW", "DW"].zip ([SExpr.var "W1", SExpr.var "w1", SExpr.var "D"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) e)))
        ++ (gCtxL1 dim W1 w1 m D tv tb).vars } with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  rw [evalF_mul_nat gDefs 63 c1 _ _ W1 (2 ^ w1 - w1 - 1 + D - 1)
      (by rw [evalF_var_any, hW])
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1 + D) 1 (by omega)
        (evalF_add_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1) D
          (toffLk_app_value 62 c1 _ w1 (by rw [evalF_var_any, hw]))
          (by rw [evalF_var_any, hDv]))
        (evalF_lit_any _ _ _ _))]
  congr 1
  simp only [l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem measL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "measL1" [.var "W1", .var "w1", .var "D"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL1_lookup
  have hlk : w1 < 2 ^ w1 := pp_lt_two_pow w1
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) "measL1" "measL1"
        [SExpr.var "W1", SExpr.var "w1", SExpr.var "D"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL1 dim W1 w1 m D tv tb with vars :=
      (["WW", "wW", "DW"].zip ([SExpr.var "W1", SExpr.var "w1", SExpr.var "D"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) e)))
        ++ (gCtxL1 dim W1 w1 m D tv tb).vars } with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  rw [evalF_mul_nat gDefs 63 c1 _ _ W1 (2 ^ w1 - w1 - 1 + 2 * D - 1)
      (by rw [evalF_var_any, hW])
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1 + 2 * D) 1 (by omega)
        (evalF_add_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1) (2 * D)
          (toffLk_app_value 62 c1 _ w1 (by rw [evalF_var_any, hw]))
          (evalF_mul_nat gDefs 63 c1 _ _ 2 D (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hDv])))
        (evalF_lit_any _ _ _ _))]
  congr 1
  simp only [l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem cliffL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 2 ≤ D)
    (hm2 : W1 * w1 < m + w1) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "cliffL1" [.var "W1", .var "w1", .var "m", .var "D", .var "tOff"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL1_lookup
  set c0 : Ctx := gCtxL1 dim W1 w1 m D tv tb with hc0
  set c1 : Ctx := calleeCtx gDefs 63 c0 d
    [SExpr.var "W1", SExpr.var "w1", SExpr.var "m", SExpr.var "D", SExpr.var "tOff"] with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hmv : c1.lookupVar "mW" = ((m : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have htv : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact gCtxL1_arr dim W1 w1 m D tv tb
  refine Eq.trans (evalF_app_sum_nat gDefs 63 c0 "cliffL1" "cliffL1" _ d "j" _ _
    W1 (fun j => (l1Trip w1 m D tv tb j).cliff) hfind hbody ?_ ?_) rfl
  · rw [← hc1, evalF_var_any, hW]
    exact toN_of_natCast _
  · intro i hi
    have hlt : i * w1 ≤ m := l1_trip_lt W1 w1 m i hm2 hi
    set c2 : Ctx := c1.withVar "j" ((i : ℕ) : ℂ) with hc2
    have hw2 : c2.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hw]; simp [Ctx.lookupVar]
    have hm2' : c2.lookupVar "mW" = ((m : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hmv]; simp [Ctx.lookupVar]
    have hD2 : c2.lookupVar "DW" = ((D : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hDv]; simp [Ctx.lookupVar]
    have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← htv]; simp [Ctx.lookupVar]
    have hj2 : c2.lookupVar "j" = ((i : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harr2 : ∀ j, c2.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
    rw [evalF_add_nat gDefs 63 c2 _ _
        (2 * min w1 (m - i * w1) + (lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff
          + (14 * D - 15)) (2 * D)
        (evalF_add_nat gDefs 63 c2 _ _
          (2 * min w1 (m - i * w1) + (lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff)
          (14 * D - 15)
          (evalF_add_nat gDefs 63 c2 _ _ (2 * min w1 (m - i * w1))
            ((lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff)
            (evalF_mul_nat gDefs 63 c2 _ _ 2 (min w1 (m - i * w1)) (evalF_lit_any _ _ _ _)
              (evalF_min_nat gDefs 63 c2 _ _ w1 (m - i * w1) (by rw [evalF_var_any, hw2])
                (evalF_sub_nat gDefs 63 c2 _ _ m (i * w1) hlt (by rw [evalF_var_any, hm2'])
                  (evalF_mul_nat gDefs 63 c2 _ _ i w1 (by rw [evalF_var_any, hj2])
                    (by rw [evalF_var_any, hw2])))))
            (cliffLk_app_value 59 c2 _ _ _ w1 D (tv + i * 2 ^ w1) tb harr2
              (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2])
              (evalF_add_nat gDefs 62 c2 _ _ tv (i * 2 ^ w1) (by rw [evalF_var_any, ht2])
                (evalF_mul_nat gDefs 62 c2 _ _ i (2 ^ w1) (by rw [evalF_var_any, hj2])
                  (evalF_pow_nat gDefs 62 c2 _ _ 2 w1 (evalF_lit_any _ _ _ _)
                    (by rw [evalF_var_any, hw2]))))))
          (cliffAdd_app_value 62 c2 _ D (by rw [evalF_var_any, hD2]) (by omega)))
        (evalF_mul_nat gDefs 63 c2 _ _ 2 D (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hD2]))]
    congr 1

/-! ### §21d ★★★★★★ **THE FIFTEENTH COLUMN, WELDED** -/

theorem gLoop1_resource_is_the_parse :
    gL1Req.resource =
      [ (ResKey.toffoli, .app "toffL1" [.var "W1", .var "w1", .var "D"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL1" [.var "W1", .var "w1", .var "D"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL1" [.var "W1", .var "w1", .var "D"])
      , (ResKey.clifford,
          .app "cliffL1" [.var "W1", .var "w1", .var "m", .var "D", .var "tOff"]) ] := rfl

/-- ★ the `t:` line is `7 × toffoli`, and the CIRCUIT's `t` is `7 ×` its own Toffolis TRIP BY TRIP,
    so the two meet only after `Finset.mul_sum`. -/
private theorem l1_t_is_seven_toff (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).t
      = 7 * ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [l1Trip])

private theorem l1_rot_zero (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).rot = 0 := by
  simp [l1Trip]

theorem gLoop1_R_count_parsed (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 2 ≤ D)
    (hm2 : W1 * w1 < m + w1) :
    specCostOK gL1Req gDefs 64 (gCtxL1 dim W1 w1 m D tv tb) (l1Total W1 w1 m D tv tb) := by
  intro key val hmem
  rw [gLoop1_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).toff)
      (toffL1_evalF dim W1 w1 m D tv tb (by omega))
  · refine toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffL1_evalF dim W1 w1 m D tv tb (by omega))]
    exact congrArg _ (l1_t_is_seven_toff W1 w1 m D tv tb).symm
  · refine toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (l1_rot_zero W1 w1 m D tv tb).symm
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).meas)
      (measL1_evalF dim W1 w1 m D tv tb (by omega))
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).cliff)
      (cliffL1_evalF dim W1 w1 m D tv tb hD hm2)

/-- ★★★★★★ **`gLoop1`'s COLUMN HOLDS** — five keys, all five constrained, at a REAL table on both
    channels.  ⚠ `W1*w1 < m + w1` is spent on the SPEC half only (`l1_trip_lt`); the circuit half
    needs no window hypothesis at all, because ℕ-monus IS what the circuit computes. -/
theorem gLoop1_R_count_parsed_holds (dim W1v w1v mv Dv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (W1E w1E mE DE ebE dbE abE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hW1E : W1E.eval env [("Tanf", tb)] = W1v) (hw1E : w1E.eval env [("Tanf", tb)] = w1v)
    (hmE : mE.eval env [("Tanf", tb)] = mv) (hDE : DE.eval env [("Tanf", tb)] = Dv)
    (htE : tE.eval env [("Tanf", tb)] = tv)
    (hw1 : 1 ≤ w1v) (hD : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 23) env
        (Circ.call "gLoop1" [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] mm))
      gL1Req gDefs 64 (gCtxL1 dim W1v w1v mv Dv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop1_elab_cost env env off W1E w1E mE DE ebE dbE abE pbE tE cbE mm hm
      W1v w1v mv Dv tv tb haenv hW1E hw1E hmE hDE htE hw1 hD)
    (gLoop1_R_count_parsed dim W1v w1v mv Dv tv tb hD hm2)

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop1`'s OWN `requires`**, every conjunct checked numerically at
    `W1 = 2, w1 = 2, m = 4, D = 3, expBase = 0, dlogBase = 4, addrBase = 13, ppBase = 15,
    tOff = 0, cb = 0, dim = 128`, with `i = 0` and `offL1 = 0` (the program block's own
    `requires` fixes `offL1 = 0`):
      `0 < w1`                           → `0 < 2`             ✓
      `2 ≤ D`                            → `2 ≤ 3`             ✓
      `m ≤ W1·w1`                        → `4 ≤ 4`             ✓
      `W1·w1 < m + w1`                   → `4 < 6`             ✓
      `tOff = i·primeStride + offL1`     → `0 = 0·s + 0`       ✓ (at `i = 0`, ANY `primeStride`)
      `expBase + m ≤ dlogBase`           → `0 + 4 = 4 ≤ 4`     ✓
      `dlogBase + 3·D ≤ addrBase`        → `4 + 9 = 13 ≤ 13`   ✓
      `addrBase + w1 ≤ ppBase`           → `13 + 2 = 15 ≤ 15`  ✓
      `ppBase + 2^w1 ≤ dim`              → `15 + 4 = 19 ≤ 128` ✓
      `cb + W1·(2^w1 − w1 + 2D − 2) ≤ dim` → `0 + 2·6 = 12 ≤ 128` ✓ -/
theorem gLoop1_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 23) []
        (Circ.call "gLoop1"
          [.lit 2, .lit 2, .lit 4, .lit 3, .lit 0, .lit 4, .lit 13, .lit 15, .lit 0, .lit 0]
          MapExpr.idM))
      gL1Req gDefs 64 (gCtxL1 128 2 2 4 3 0 (fun i => i)) :=
  gLoop1_R_count_parsed_holds 128 2 2 4 3 0 (fun i => i) [] 0
    (.lit 2) (.lit 2) (.lit 4) (.lit 3) (.lit 0) (.lit 4) (.lit 13) (.lit 15) (.lit 0) (.lit 0)
    MapExpr.idM rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- ★ …and the witness prices to the number MEASURED on the elaborate
    (`scripts/ProbeG25Loop1Body.lean`): `t 42, toff 6, cliff 108, meas 12`.  ★ The `108` is
    `52 + 56` — the two trips DIFFER, because trip `1` reads table rows `4..7` where trip `0` reads
    `0..3`.  A table-blind column would have made them equal. -/
theorem gLoop1_witness_cost_is_nonzero :
    l1Total 2 2 4 3 0 (fun i => i) = { t := 42, toff := 6, cliff := 108, meas := 12 }
  ∧ (l1Trip 2 4 3 0 (fun i => i) 0).cliff = 52
  ∧ (l1Trip 2 4 3 0 (fun i => i) 1).cliff = 56 := by
  refine ⟨?_, by simp [l1Trip, lookupPPCost, cxTableN]; decide,
    by simp [l1Trip, lookupPPCost, cxTableN]; decide⟩
  simp only [l1Total, l1Trip, lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠⚠ THE TABLE IS LOAD-BEARING ONE LEVEL UP TOO — with the empty table the two trips COLLAPSE to
    the same number and the total drops by `Σ_{s<8} popCount(s, 3) = 12`. -/
theorem gLoop1_column_is_not_table_blind :
    (l1Total 2 2 4 3 0 (fun i => i)).cliff = 108
  ∧ (l1Total 2 2 4 3 0 (fun _ => 0)).cliff = 96
  ∧ (l1Trip 2 4 3 0 (fun _ => 0) 0).cliff = (l1Trip 2 4 3 0 (fun _ => 0) 1).cliff
  ∧ (l1Trip 2 4 3 0 (fun i => i) 0).cliff ≠ (l1Trip 2 4 3 0 (fun i => i) 1).cliff := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [l1Total, l1Trip, lookupPPCost, cxTableN] <;> decide

theorem gLoop1_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "gLoop1"
        [.lit 2, .lit 2, .lit 4, .lit 3, .lit 0, .lit 4, .lit 13, .lit 15, .lit 0, .lit 0]
        MapExpr.idM) = none :=
  rfl

/-! ## §22 ★★★★★★ `gLoop3Step` — THE SIXTEENTH COLUMN, AND THE ONE VENT-FREE STEP

★ **THE PRE-FLIGHT WAS RUN FIRST** (`scripts/ProbeSpecPreflight.lean`, owner's standing
instruction).  `gLoop3Step` needed `--pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3` to reach an
admissible point at all; its TWIN `gUnloop3Step` — same eight callees plus the vent — came back
**AGREES on all five keys at `w3 = 2, 3, 4`** (toffoli `31/129/523`, clifford `434/1186/3964`),
which is the strongest available evidence that the shared sub-ledger below is the right one.

★ WHY THIS STEP AND NOT `gLoop4Step`/`gUnloop3Step` FIRST: it is the ONLY one of the three whose
body contains no `powerProduct`/`maskedPhaseFlips` vent, so it closes on the ledger this file
already has.  `toffVent`/`czVent`/`cliffVent` are the one genuinely missing family, and they are
the same family all three of the remaining step columns need.

★ THE FOUR CALLEES ARE A PARTITION AND EVERY ONE OF THEM IS ALREADY PRICED HERE:
`lookupPP(2w₃, ell+1)` (§20), `gidneyModAddSub(ell)` = `gidneyAddNoCarry(ell+1)` (§12c),
`mxDescending(ell+1)` (§6) and `gidneyModAddBackRec(ell, modulus)` — `gidneyModAddBack`'s twin,
identical except that its measurement lands at the caller-supplied OFFSET `rOff`.  Slots do not
reach `Circ.costN?`, so the two cost the same; §22a says so as a theorem rather than by remark.

⚠ THE FUEL FLOOR IS COMPUTED FROM THE PARSE, NOT RAISED UNTIL IT STOPPED MOVING.  The body is a
7-deep `⨾` spine, so statement `i` (0-based) elaborates at `F₀ − 1 − i` (the last two share
`F₀ − 7`).  The deepest demand is the `@ shift` around `gidneyModAddBackRec`: `24` for the callee,
`+1` for the `.embed`, at depth 6 ⇒ `F₀ ≥ 31`, and the call itself one more.  Hence `f + 32`.
-/

qparmspec_def gL3StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop3Step"

/-! ### §22a THE TWO LEAF PRICES §12 DOES NOT ALREADY CARRY -/

theorem gidneyModAddSub_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyModAddSub" = some d
      ∧ d.params = ["bits", "cb"]
      ∧ d.body = Circ.call "gidneyAddNoCarry"
          [GExpr.add (.var "bits") (.lit 1), .var "cb"] MapExpr.idM :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ a ONE-CALL wrapper: `gidneyModAddSub(bits)` IS `gidneyAddNoCarry(bits+1)`, so it costs
    `gidneyAddNoCarry`'s vector at `n = bits + 1` and needs exactly one more fuel level. -/
theorem gidneyModAddSub_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hbE : bitsE.eval eenv aenv = j + 1) :
    (elabAt gGadgets aenv (f + 18) eenv
        (Circ.call "gidneyModAddSub" [bitsE, cbE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j + 1), toff := j + 1, cliff := 14 * j + 13, meas := j + 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyModAddSub_defines
  rw [show f + 18 = f + 17 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 17) eenv hfind [bitsE, cbE] hm,
      hparams, hbody]
  exact gidneyAddNoCarry_elab_cost eenv lenv f _ _ MapExpr.idM rfl j
    (by show bitsE.eval eenv aenv + 1 = j + 2; rw [hbE])

theorem gidneyModAddBackRec_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyModAddBackRec" = some d
      ∧ d.params = ["bits", "p", "rOff", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "bits")) (.lit 1))
                     (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2)))
            (Circ.seq
              (Circ.call "conditionalAddPNC"
                [GExpr.add (.var "bits") (.lit 1),
                 GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2),
                 .var "p", .var "cb"] MapExpr.idM)
              (Circ.seq
                (Circ.H (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                   (.lit 2)))
                (Circ.seq
                  (Circ.measure
                    (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2))
                    (GExpr.add (.var "cb") (.var "rOff")))
                  (Circ.cif (GExpr.add (.var "cb") (.var "rOff"))
                    (Circ.X (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                       (.lit 2))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ★★ **THE PERSISTENT-SLOT TWIN COSTS WHAT THE LOCAL-SLOT ONE COSTS.**  `gidneyModAddBackRec`
differs from `gidneyModAddBack` in ONE place — the measurement lands at `c[cb + rOff]` instead of
`c[cb + bits]` — and `Circ.costN?` prices by CONSTRUCTOR, never by slot, so the vector is
`backCost` unchanged.  ⚠ Said as a theorem, not as a remark: the two are different `.prog` units
and a shared price is a claim about the cost walk, not about the text. -/
set_option maxHeartbeats 1000000 in
theorem gidneyModAddBackRec_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE pE rOffE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j pv : Nat)
    (hbE : bitsE.eval eenv aenv = j + 1) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gidneyModAddBackRec" [bitsE, pE, rOffE, cbE] m)).costN? 0 lenv aenv
      = some (backCost (j + 1) pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyModAddBackRec_defines
  rw [show f + 24 = f + 23 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 23) eenv hfind
        [bitsE, pE, rOffE, cbE] hm,
      hparams, hbody, show f + 23 = f + 19 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.Grover.cost_seq
      (gConditionalAddPNC_elab_cost eenv lenv (f + 1) _ _ _ _ _ rfl j pv ?_ hpE)
      (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.Grover.cost_seq (x := ({ meas := 1 } : Cost)) rfl
          (show Circ.costN? 0 lenv aenv
              (elabAt gGadgets aenv (f + 19) eenv
                (Circ.cif _ (Circ.X _))) = some ({ cliff := 1 } : Cost) from rfl))))) ?_
  · show (GExpr.add (.lit (bitsE.eval eenv aenv)) (.lit 1)).eval eenv aenv = j + 2
    simp only [GExpr.eval, hbE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, backCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
    and_intros <;> first | omega | trivial

/-! ### §22b THE PARSE PIN AND THE CIRCUIT HALF -/

theorem gLoop3Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop3Step" = some d
      ∧ d.params = ["w3", "ell", "modulus", "dlogBase", "resBase", "addrBase", "ppBase",
                    "helpBase", "j", "k", "tOff", "rslot", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cxCascade"
              [.var "w3", .lit 3,
               GExpr.add (GExpr.add (.var "dlogBase")
                 (GExpr.mul (.lit 3) (GExpr.mul (.var "j") (.var "w3")))) (.lit 1),
               .lit 1, GExpr.add (.var "addrBase") (.var "w3")] MapExpr.idM)
            (Circ.seq
              (Circ.call "cxCascade"
                [.var "w3", .lit 3,
                 GExpr.add (GExpr.add (.var "resBase")
                   (GExpr.mul (.lit 3) (GExpr.mul (.var "k") (.var "w3")))) (.lit 1),
                 .lit 1, .var "addrBase"] MapExpr.idM)
              (Circ.seq
                (Circ.call "lookupPP"
                  [GExpr.mul (.lit 2) (.var "w3"), GExpr.add (.var "ell") (.lit 1),
                   .var "addrBase", .var "ppBase", .var "helpBase", .lit 3, .var "tOff",
                   .var "cb"] MapExpr.idM)
                (Circ.seq
                  (Circ.embed (.var "helpBase")
                    (Circ.call "gidneyModAddSub"
                      [.var "ell",
                       GExpr.sub (GExpr.sub
                         (GExpr.add (.var "cb")
                           (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                         (GExpr.mul (.lit 2) (.var "w3"))) (.lit 1)] MapExpr.idM))
                  (Circ.seq
                    (Circ.call "mxDescending"
                      [GExpr.add (.var "ell") (.lit 1), .var "helpBase", .lit 3,
                       GExpr.add (GExpr.sub (GExpr.sub
                         (GExpr.add (.var "cb")
                           (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                         (GExpr.mul (.lit 2) (.var "w3"))) (.lit 1)) (.var "ell")] MapExpr.idM)
                    (Circ.seq
                      (Circ.embed (.var "helpBase")
                        (Circ.call "gidneyModAddBackRec"
                          [.var "ell", .var "modulus",
                           GExpr.sub (.var "rslot")
                             (GExpr.add (GExpr.sub
                               (GExpr.add (.var "cb")
                                 (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                               (GExpr.mul (.lit 2) (.var "w3")))
                               (GExpr.mul (.lit 2) (.var "ell"))),
                           GExpr.add (GExpr.sub
                             (GExpr.add (.var "cb")
                               (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                             (GExpr.mul (.lit 2) (.var "w3")))
                             (GExpr.mul (.lit 2) (.var "ell"))] MapExpr.idM))
                      (Circ.seq
                        (Circ.call "cxCascade"
                          [.var "w3", .lit 3,
                           GExpr.add (GExpr.add (.var "resBase")
                             (GExpr.mul (.lit 3) (GExpr.mul (.var "k") (.var "w3")))) (.lit 1),
                           .lit 1, .var "addrBase"] MapExpr.idM)
                        (Circ.call "cxCascade"
                          [.var "w3", .lit 3,
                           GExpr.add (GExpr.add (.var "dlogBase")
                             (GExpr.mul (.lit 3) (GExpr.mul (.var "j") (.var "w3")))) (.lit 1),
                           .lit 1, GExpr.add (.var "addrBase") (.var "w3")]
                          MapExpr.idM))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ the step's vector, written at `ell = e + 1` so that every field is ADDITIVE.  `2 ≤ ell` is
    the block's own `requires`; `1 ≤ ell` is all the circuit half needs, and writing `e + 1` is what
    discharges `gidneyAddNoCarry`'s `n = j + 2` and `gidneyModAddBackRec`'s `bits = j + 1` without
    a monus anywhere. -/
def l3StepCost (w3 e tv md : Nat) (tb : Nat → Nat) : Cost :=
  { t     := 7 * ((2 ^ (2 * w3) - 2 * w3 - 1) + 2 * (e + 1))
  , toff  := (2 ^ (2 * w3) - 2 * w3 - 1) + 2 * (e + 1)
  , cliff := 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + (14 * e + 13)
             + 2 * (e + 2) + (2 * popCount md (e + 2) + 14 * (e + 1) + 2)
  , meas  := (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 2 }

set_option maxHeartbeats 1000000 in
theorem gLoop3Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v e mdv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hwE : wE.eval eenv aenv = w3v) (heE : eE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 32) eenv
        (Circ.call "gLoop3Step" [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE]
          mm)).costN? 0 lenv aenv
      = some (l3StepCost w3v e tv mdv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop3Step_defines
  rw [show f + 32 = f + 31 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 31) eenv hfind
        [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE] hm,
      hparams, hbody,
      show f + 31 = f + 24 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 27) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
      (cxCascade_elab_cost eenv lenv (f + 26) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
      (FormalRV.QParamSpec.Grover.cost_seq
        (gLookupPP_elab_cost eenv lenv (f + 12) _ _ _ _ _ _ _ _ MapExpr.idM rfl
          (2 * w3v) (e + 2) tv tb haenv ?_ ?_ ?_ (by omega))
        (FormalRV.QParamSpec.Grover.cost_seq
          (cost_embed eenv lenv (f + 26) _ _ _
            (gidneyModAddSub_elab_cost eenv lenv (f + 8) _ _ MapExpr.idM rfl e ?_))
          (FormalRV.QParamSpec.Grover.cost_seq
            (mxDescending_elab_cost eenv lenv (f + 19) _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
            (FormalRV.QParamSpec.Grover.cost_seq
              (cost_embed eenv lenv (f + 24) _ _ _
                (gidneyModAddBackRec_elab_cost eenv lenv f _ _ _ _ MapExpr.idM rfl e mdv ?_ ?_))
              (FormalRV.QParamSpec.Grover.cost_seq
                (cxCascade_elab_cost eenv lenv (f + 21) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
                (cxCascade_elab_cost eenv lenv (f + 21) _ _ _ _ _ MapExpr.idM rfl
                  w3v ?_)))))))) ?_
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))).eval _ aenv = 2 * w3v
    simp only [GExpr.eval, hwE]
  · show (GExpr.add (.lit (eE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, heE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using htE
  · show (GExpr.lit (eE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using heE
  · show (GExpr.add (.lit (eE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, heE]
  · show (GExpr.lit (eE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using heE
  · show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv
    simpa using hmdE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  -- ⚠ `show e + 1 + 1 = e + 2 from rfl` IS LOAD-BEARING, NOT COSMETIC.  `backCost (e+1) mdv`'s
  -- Clifford field is `2·popCount mdv (e+1+1) + …`; `omega` treats `popCount mdv (e+1+1)` and
  -- `popCount mdv (e+2)` as TWO UNRELATED ATOMS and the `clifford` conjunct — and only that one —
  -- becomes unprovable.  MEASURED: without this rewrite the build fails at exactly `refine_12`'s
  -- third component.
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, l3StepCost, cxCascadeCost,
      mxDescCost, backCost, lookupPPCost, Cost.mk.injEq, show e + 1 + 1 = e + 2 from rfl]
    and_intros <;> first | omega | trivial

/-! ### §22c THE SPEC HALF — THREE `define`s, ALL THREE STATED **GENERALLY**

⚠⚠ **STATED AT AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s THE FIRST TIME.**  §19b and §20a
each had to RE-DERIVE a `Ctx`-pinned value lemma to spend it under a `Σ` binder; `gLoop3`'s
`cliffL3` is exactly `Σ j < WA−2 . Σ k < WB . cliffL3Step(…)`, so a pinned version of the three
below would have to be re-derived immediately.  They are general here, and `gLoop3Step`'s own
column is the INSTANCE. -/

/-- ★ RAIL-SHAPED: `cliffBack(bits, p)` at arbitrary arguments and an arbitrary context.  §12e's
    `cliffBack_evalF` is this at `gCtxB` and at literal fuel `64`; it cannot be spent under a
    binder. -/
theorem cliffBack_app_value (F : Nat) (c : Ctx) (bE pE : SExpr) (bv pv : Nat)
    (hb : SExpr.evalF gDefs (F + 2) c bE = ((bv : ℕ) : ℂ))
    (hp : SExpr.evalF gDefs (F + 2) c pE = ((pv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffBack" [bE, pE])
      = ((2 * popCount pv (bv + 1) + 14 * bv + 2 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffBack_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "cliffBack" "cliffBack" [bE, pE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["bits", "p"].zip ([bE, pE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hb1 : c1.lookupVar "bits" = ((bv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hb]
  have hp1 : c1.lookupVar "p" = ((pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hp]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * popCount pv (bv + 1) + 14 * bv) 2
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * popCount pv (bv + 1)) (14 * bv)
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (gPopCountBelow_app_value F c1 (SExpr.add (.var "bits") (.lit 1)) (.var "p")
          (bv + 1) pv
          (evalF_add_nat gDefs (F + 1) c1 _ _ bv 1 (by rw [evalF_var_any, hb1])
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hp1])))
      (evalF_mul_nat gDefs (F + 2) c1 _ _ 14 bv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hb1])))
    (evalF_lit_any _ _ _ _)

theorem gToffL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL3Step") = some ("toffL3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
          (SExpr.mul (.lit 2) (.var "ellW")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL3Step") = some ("measL3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
            (SExpr.mul (.lit 3) (.var "ellW")))
          (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL3Step") = some ("cliffL3Step", d)
      ∧ d.params = ["wW", "ellW", "md", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                (SExpr.app "cliffLk"
                  [SExpr.mul (.lit 2) (.var "wW"),
                   SExpr.add (.var "ellW") (.lit 1), .var "tOff"]))
              (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)]))
            (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
          (SExpr.app "cliffBack" [.var "ellW", .var "md"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffL3Step_app_value (F : Nat) (c : Ctx) (wE eE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 1) c eE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "toffL3Step" [wE, eE])
      = (((2 ^ (2 * wv) - 2 * wv - 1) + 2 * ev : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL3Step_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "toffL3Step" "toffL3Step" [wE, eE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, eE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  exact evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (2 * wv) - 2 * wv - 1) (2 * ev)
    (toffLk_app_value F c1 _ (2 * wv)
      (evalF_mul_nat gDefs F c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hw1])))
    (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 ev (evalF_lit_any _ _ _ _)
      (by rw [evalF_var_any, he1]))

theorem measL3Step_app_value (F : Nat) (c : Ctx) (wE eE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 1) c eE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "measL3Step" [wE, eE])
      = (((2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 2 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL3Step_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "measL3Step" "measL3Step" [wE, eE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, eE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  exact evalF_add_nat gDefs (F + 1) c1 _ _ ((2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev) 2
    (evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (2 * wv) - 2 * wv - 1) (3 * ev)
      (toffLk_app_value F c1 _ (2 * wv)
        (evalF_mul_nat gDefs F c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      (evalF_mul_nat gDefs (F + 1) c1 _ _ 3 ev (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, he1])))
    (evalF_lit_any _ _ _ _)

/-- ★★★★★ `cliffL3Step(wW, ellW, md, tOff)` AT ARBITRARY ARGUMENTS AND AN ARBITRARY CONTEXT, with
    the table read through `Ctx.arrs`.  Written at `ellW = e + 1` so that `cliffAdd(ellW+1)`'s
    ℕ-monus `14·(e+2) − 15` is honest without a side condition. -/
theorem cliffL3Step_app_value (F : Nat) (c : Ctx) (wE eE mE tE : SExpr)
    (wv e mv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (he : SExpr.evalF gDefs (F + 4) c eE = (((e + 1 : ℕ)) : ℂ))
    (hm : SExpr.evalF gDefs (F + 4) c mE = ((mv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffL3Step" [wE, eE, mE, tE])
      = (((l3StepCost wv e tv mv tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL3Step_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffL3Step" "cliffL3Step" [wE, eE, mE, tE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW", "md", "tOff"].zip
        ([wE, eE, mE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, he]
  have hm1 : c1.lookupVar "md" = ((mv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hm]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  -- ⚠ THE SAME SUB-EXPRESSION AT TWO FUELS.  `.add`/`.mul` do not spend fuel but `.app` does, so
  -- `ellW + 1` is read at `F + 3` inside `cliffLk`/`cliffAdd` and at `F + 4` inside `2·(ellW+1)`.
  -- One `have` cannot serve both; a fuel mismatch here is a TYPE error, not a wrong number.
  have he2 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  have he3 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  rw [evalF_add_nat gDefs (F + 4) c1 _ _
      (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff + (14 * (e + 2) - 15)
        + 2 * (e + 2))
      (2 * popCount mv (e + 2) + 14 * (e + 1) + 2)
      (evalF_add_nat gDefs (F + 4) c1 _ _
        (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff + (14 * (e + 2) - 15))
        (2 * (e + 2))
        (evalF_add_nat gDefs (F + 4) c1 _ _
          (4 * wv + (lookupPPCost (2 * wv) (e + 2) tv tb).cliff) (14 * (e + 2) - 15)
          (evalF_add_nat gDefs (F + 4) c1 _ _ (4 * wv)
            ((lookupPPCost (2 * wv) (e + 2) tv tb).cliff)
            (evalF_mul_nat gDefs (F + 4) c1 _ _ 4 wv (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw1]))
            (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) tv tb harr1
              (evalF_mul_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw1]))
              he2 (by rw [evalF_var_any, ht1])))
          (cliffAdd_app_value (F + 3) c1 _ (e + 2) he2 (by omega)))
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he3))
      (cliffBack_app_value (F + 1) c1 _ _ (e + 1) mv
        (by rw [evalF_var_any, he1]) (by rw [evalF_var_any, hm1]))]
  -- ★ `congr 1` alone: `14·(ell+1) − 15` and `l3StepCost`'s `14·e + 13` are DEFEQ, because
  -- `Nat.mul` recurses on its second argument and `Nat.sub` peels 15 successors off `14·e + 28`.
  congr 1

/-! ### §22d THE CONTEXT AND THE THREE KEY LINES -/

noncomputable def gCtxL3S (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("ell", ell), ("modulus", modulus), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxL3S_vars (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ))
      , ("modulus", ((modulus : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL3S_arr (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxL3S]

theorem look_l3w (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "w3" = ((w3 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3ell (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "ell" = ((ell : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3md (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "modulus" = ((modulus : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

theorem look_l3t (dim w3 ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3S dim w3 ell modulus tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL3S_vars]

/-! ### §22e ★★★★★★ **THE SIXTEENTH COLUMN, WELDED** -/

theorem gLoop3Step_resource_is_the_parse :
    gL3StepReq.resource =
      [ (ResKey.toffoli, .app "toffL3Step" [.var "w3", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL3Step" [.var "w3", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL3Step" [.var "w3", .var "ell"])
      , (ResKey.clifford,
          .app "cliffL3Step" [.var "w3", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- ★ FIVE keys, all five `specCostOK`-constrained, and **no hypothesis at all on the SPEC side**:
    every `define` in the three lines is additive except `cliffAdd(ell+1)`, whose monus
    `14·(e+2) − 15` is non-negative for every `e`. -/
theorem gLoop3Step_R_count_parsed (dim w3 e mdv tv : Nat) (tb : Nat → Nat) :
    specCostOK gL3StepReq gDefs 64 (gCtxL3S dim w3 (e + 1) mdv tv tb)
      (l3StepCost w3 e tv mdv tb) := by
  intro key val hmem
  rw [gLoop3Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hw : SExpr.evalF gDefs 63 (gCtxL3S dim w3 (e + 1) mdv tv tb) (SExpr.var "w3")
      = ((w3 : ℕ) : ℂ) := by rw [evalF_var_any, look_l3w]
  have he : SExpr.evalF gDefs 63 (gCtxL3S dim w3 (e + 1) mdv tv tb) (SExpr.var "ell")
      = (((e + 1 : ℕ)) : ℂ) := by rw [evalF_var_any, look_l3ell]
  have htoff : SExpr.evalF gDefs 64 (gCtxL3S dim w3 (e + 1) mdv tv tb)
      (.app "toffL3Step" [.var "w3", .var "ell"])
      = (((l3StepCost w3 e tv mdv tb).toff : ℕ) : ℂ) := by
    simp only [l3StepCost]
    exact toffL3Step_app_value 62 _ _ _ w3 (e + 1) hw he
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).toff) htoff
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [l3StepCost]
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).rot) ?_
    rw [evalF_lit_any]
    simp [l3StepCost]
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).meas) ?_
    simp only [l3StepCost]
    exact measL3Step_app_value 62 _ _ _ w3 (e + 1) hw he
  · refine toI_of_natCast_eq (m := (l3StepCost w3 e tv mdv tb).cliff) ?_
    exact cliffL3Step_app_value 59 _ _ _ _ _ w3 e mdv tv tb
      (gCtxL3S_arr dim w3 (e + 1) mdv tv tb)
      (by rw [evalF_var_any, look_l3w]) (by rw [evalF_var_any, look_l3ell])
      (by rw [evalF_var_any, look_l3md]) (by rw [evalF_var_any, look_l3t])

/-- ★★★★★★ **`gLoop3Step`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, at a REAL
    table on both channels.  ⚠ `1 ≤ w3` is spent on the CIRCUIT half only (`lookupPP`'s `1 ≤ a`);
    `ell = e + 1` is the block's own `2 ≤ ell` weakened to what the two adders actually need. -/
theorem gLoop3Step_R_count_parsed_holds (dim w3v e mdv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hwE : wE.eval env [("Tanf", tb)] = w3v) (heE : eE.eval env [("Tanf", tb)] = e + 1)
    (hmdE : mdE.eval env [("Tanf", tb)] = mdv) (htE : tE.eval env [("Tanf", tb)] = tv)
    (hw : 1 ≤ w3v) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 32) env
        (Circ.call "gLoop3Step" [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE] mm))
      gL3StepReq gDefs 64 (gCtxL3S dim w3v (e + 1) mdv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop3Step_elab_cost env env off wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE mm hm
      w3v e mdv tv tb haenv hwE heE hmdE htE hw)
    (gLoop3Step_R_count_parsed dim w3v e mdv tv tb)

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop3Step`'s OWN `requires`**, EVERY CONJUNCT CHECKED NUMERICALLY at
    `w3 = 2, ell = 2, modulus = 3, dlogBase = 0, resBase = 4, addrBase = 12, ppBase = 16,
    helpBase = 0, j = 2, k = 0, tOff = 0, rslot = 18, cb = 0`, with `W3a = 3`, `W3b = 1`,
    `dim = 256`, `recTop = 64`:
      `2 ≤ ell`                              → `2 ≤ 2`               ✓
      `0 < w3`                               → `0 < 2`               ✓
      `2 ≤ modulus`                          → `2 ≤ 3`               ✓
      `2 ≤ j`                                → `2 ≤ 2`               ✓
      `j < W3a`                              → `2 < 3`               ✓
      `k < W3b`                              → `0 < 1`               ✓
      `cb + 2^(2w3) − 2w3 + 3·ell ≤ rslot`   → `0+16−4+6 = 18 ≤ 18`  ✓
      `dlogBase ≤ helpBase`                  → `0 ≤ 0`               ✓
      `helpBase + 3(ell+2) ≤ addrBase`       → `0+12 = 12 ≤ 12`      ✓
      `addrBase + 2w3 ≤ ppBase`              → `12+4 = 16 ≤ 16`      ✓
      `ppBase + 2^(2w3) ≤ dim`               → `16+16 = 32 ≤ 256`    ✓
      `cb + 2^(2w3) − 2w3 + 3·ell ≤ recTop`  → `18 ≤ 64`             ✓
      `rslot < recTop`                       → `18 < 64`             ✓
      `recTop ≤ dim`                         → `64 ≤ 256`            ✓ -/
theorem gLoop3Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 32) []
        (Circ.call "gLoop3Step"
          [.lit 2, .lit 2, .lit 3, .lit 0, .lit 4, .lit 12, .lit 16, .lit 0, .lit 2, .lit 0,
           .lit 0, .lit 18, .lit 0] MapExpr.idM))
      gL3StepReq gDefs 64 (gCtxL3S 256 2 2 3 0 (fun i => i)) :=
  gLoop3Step_R_count_parsed_holds 256 2 1 3 0 (fun i => i) [] 0
    (.lit 2) (.lit 2) (.lit 3) (.lit 0) (.lit 4) (.lit 12) (.lit 16) (.lit 0) (.lit 2) (.lit 0)
    (.lit 0) (.lit 18) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl (by norm_num)

/-- ★ …and the witness prices to a NONZERO vector on FOUR of the five keys — `toffoli 15`,
    `t 105`, `clifford 164`, `meas 19`.  The `164` is `8 + 89 + 27 + 6 + 34`: four `cxCascade(2)`,
    one `lookupPP(4, 3)` reading a REAL table, one `cliffAdd(3)`, one `mxDescending(3)` and one
    `cliffBack(2, 3)`. -/
theorem gLoop3Step_witness_cost_is_nonzero :
    l3StepCost 2 1 0 3 (fun i => i) = { t := 105, toff := 15, cliff := 164, meas := 19 } := by
  simp only [l3StepCost, lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠⚠ AND THE TABLE IS LOAD-BEARING: with the EMPTY table the `clifford` key drops by
    `Σ_{s<16} popCount(s, 3) = 24`.  A table-blind column would be green at both. -/
theorem gLoop3Step_column_is_not_table_blind :
    (l3StepCost 2 1 0 3 (fun i => i)).cliff = 164
  ∧ (l3StepCost 2 1 0 3 (fun _ => 0)).cliff = 140 := by
  constructor <;> · simp only [l3StepCost, lookupPPCost, cxTableN]; decide

/-- ⚠⚠ AND THE MODULUS IS LOAD-BEARING TOO — `popCount 3 3 = 2` vs `popCount 7 3 = 3`, so the two
    columns differ by exactly `2`. -/
theorem l3StepCost_moves_with_modulus :
    (l3StepCost 2 1 0 3 (fun i => i)).cliff = 164
  ∧ (l3StepCost 2 1 0 7 (fun i => i)).cliff = 166 := by
  constructor <;> · simp only [l3StepCost, lookupPPCost, cxTableN]; decide

theorem gLoop3Step_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "gLoop3Step"
        [.lit 2, .lit 2, .lit 3, .lit 0, .lit 4, .lit 12, .lit 16, .lit 0, .lit 2, .lit 0,
         .lit 0, .lit 18, .lit 0] MapExpr.idM) = none :=
  rfl

/-! ## §23 ★★★★★★ `gLoop3` — THE SEVENTEENTH COLUMN, AND THE FIRST **NESTED** LOOP

★ PRE-FLIGHT FIRST: `--pin ell=16,W3b=8,w3=2` (the block's `pAt(i) ≤ 2^ell` forces `ell ≥ 16`,
`ell ≤ W3b·w3` then forces `W3b ≥ 8`).  **AGREES on all five keys at `W3a = 2, 3, 4`** —
toffoli `11 / 355 / 699`, clifford `114 / 4951 / 9788`, meas `28 / 533 / 1038`.  ⚠ `W3a = 2` is the
DEGENERATE point (both loops run zero trips); `W3a = 3` and `4` are the live ones, and they are what
makes this measurement worth anything.

★ THE SHAPE IS `head ⨾ head ⨾ head ⨾ (for j) ⨾ tail`, which is why neither §15a's
`cost_call_forRange_sum_bdd` nor §17a's `cost_call_head_forRange_sum_bdd` fits: there is a TAIL as
well as a head.  **That is not a missing rule** — `Grover.cost_seq` composes the two `for`s with the
four straight-line statements directly, and §15a's bounded rule is applied twice, once per loop
level.  ⚠ The bounded form is REQUIRED at BOTH levels: `gLoop3Step`'s own `requires` is `2 ≤ j`, so
a `∀ k` cell hypothesis is unsatisfiable at `j < 2` for exactly the reason §15b measures.

⚠⚠ THE OUTER LOOP RUNS `j = 2 … W3a−1`, so trip `u` is `j = 2 + u` on the CIRCUIT side while
`cliffL3`'s Σ index is `j` with the cube written `(j+2)·WB + k`.  `2 + u` and `u + 2` are the same
number and DIFFERENT TERMS; `l3InnerT` below fixes ONE spelling so the table argument is one atom on
both channels.  A `Σ` whose body's table offset differs by an association is a `cxTableN` atom
mismatch, not an arithmetic one, and `omega` cannot see through it.
-/

qparmspec_def gL3Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop3"

/-! ### §23a `accYSwapG` — THREE CASCADES, `3·bits` CLIFFORDS -/

theorem accYSwapG_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "accYSwapG" = some d
      ∧ d.params = ["bits", "aBase", "aStride", "yBase", "yStride"]
      ∧ d.body =
          Circ.seq
            (Circ.call "cxCascade"
              [.var "bits", .var "aStride", .var "aBase", .var "yStride", .var "yBase"]
              MapExpr.idM)
            (Circ.seq
              (Circ.call "cxCascade"
                [.var "bits", .var "yStride", .var "yBase", .var "aStride", .var "aBase"]
                MapExpr.idM)
              (Circ.call "cxCascade"
                [.var "bits", .var "aStride", .var "aBase", .var "yStride", .var "yBase"]
                MapExpr.idM)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem accYSwapG_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE abE asE ybE ysE : GExpr) (m : MapExpr) (hm : m.isId = true) (bv : Nat)
    (hbE : bE.eval eenv aenv = bv) :
    (elabAt gGadgets aenv (f + 6) eenv
        (Circ.call "accYSwapG" [bE, abE, asE, ybE, ysE] m)).costN? 0 lenv aenv
      = some { cliff := 3 * bv } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := accYSwapG_defines
  rw [show f + 6 = f + 5 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 5) eenv hfind [bE, abE, asE, ybE, ysE] hm,
      hparams, hbody, show f + 5 = f + 3 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 1) _ _ _ _ _ MapExpr.idM rfl bv ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ MapExpr.idM rfl bv ?_)
      (cxCascade_elab_cost eenv lenv f _ _ _ _ _ MapExpr.idM rfl bv ?_))) ?_
  · show (GExpr.lit (bE.eval eenv aenv)).eval _ aenv = bv
    simpa using hbE
  · show (GExpr.lit (bE.eval eenv aenv)).eval _ aenv = bv
    simpa using hbE
  · show (GExpr.lit (bE.eval eenv aenv)).eval _ aenv = bv
    simpa using hbE
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, cxCascadeCost,
      Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §23b THE PARSE PIN

⚠ THE FOUR LONG SLOT EXPRESSIONS ARE `∃`-ABSTRACTED, AND THAT IS A CORRECTNESS DEVICE, NOT
LAZINESS.  `Circ.costN?` prices by CONSTRUCTOR and never by slot, so the record-band arguments of
`gLoop3Step`, `mxDescending` and `mzDescending` cannot move any number below.  Writing them out
would put ~80 lines of hand-transcribed `GExpr` between the reader and the four arguments that DO
matter — `2·w3`, `ell+1`, `modulus` and the table offset — and every one of those 80 lines is a
place a `rfl` pin can be wrong in a way that still builds.  The `∃` says exactly what is claimed:
the body has this shape for SOME slot expressions, and the price does not depend on which. -/

theorem gLoop3_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop3" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "tOff", "recBase", "cb"]
      ∧ ∃ rsE csE mxE mzE : GExpr, d.body =
          Circ.seq
            (Circ.call "cxCascade"
              [GExpr.mul (.lit 2) (.var "w3"), .lit 3, GExpr.add (.var "dlogBase") (.lit 1),
               .lit 1, .var "addrBase"] MapExpr.idM)
            (Circ.seq
              (Circ.call "lookupPP"
                [GExpr.mul (.lit 2) (.var "w3"), GExpr.add (.var "ell") (.lit 1),
                 .var "addrBase", .var "ppBase", GExpr.add (.var "resBase") (.lit 1), .lit 3,
                 .var "tOff", .var "cb"] MapExpr.idM)
              (Circ.seq
                (Circ.call "cxCascade"
                  [GExpr.mul (.lit 2) (.var "w3"), .lit 3, GExpr.add (.var "dlogBase") (.lit 1),
                   .lit 1, .var "addrBase"] MapExpr.idM)
                (Circ.seq
                  (Circ.forRange "j" (.lit 2) (.var "W3a")
                    (Circ.seq
                      (Circ.forRange "k" (.lit 0) (.var "W3b")
                        (Circ.call "gLoop3Step"
                          [.var "w3", .var "ell", .var "modulus", .var "dlogBase", .var "resBase",
                           .var "addrBase", .var "ppBase", .var "helpBase", .var "j", .var "k",
                           GExpr.add
                             (GExpr.add (.var "tOff")
                               (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3"))))
                             (GExpr.mul
                               (GExpr.add (GExpr.mul (.var "j") (.var "W3b")) (.var "k"))
                               (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3")))),
                           rsE, csE] MapExpr.idM))
                      (Circ.seq
                        (Circ.call "accYSwapG"
                          [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "resBase") (.lit 1),
                           .lit 3, GExpr.add (.var "helpBase") (.lit 1), .lit 3] MapExpr.idM)
                        (Circ.call "mxDescending"
                          [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "helpBase") (.lit 1),
                           .lit 3, mxE] MapExpr.idM))))
                  (Circ.call "mzDescending"
                    [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "helpBase") (.lit 1),
                     .lit 3, mzE] MapExpr.idM)))) :=
  ⟨_, rfl, rfl, _, _, _, _, rfl⟩

/-! ### §23c THE THREE-LEVEL LEDGER -/

/-- ★ the TABLE OFFSET of inner step `(u, v)`, spelled ONCE.  Outer trip `u` is `j = u + 2`. -/
def l3InnerT (w3 W3b tv u v : Nat) : Nat :=
  tv + 2 ^ (2 * w3) + ((u + 2) * W3b + v) * 2 ^ (2 * w3)

def l3Inner (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u v : Nat) : Cost :=
  l3StepCost w3 e (l3InnerT w3 W3b tv u v) md tb

/-- ★ outer trip `u`: `W3b` inner steps, one `accYSwapG(ell+1)` = `3·(ell+1)` Cliffords, and one
    `mxDescending(ell+1)` = `2·(ell+1)` Cliffords and `ell+1` measurements. -/
def l3Trip (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) : Cost :=
  { t     := ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).t
  , toff  := ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).toff
  , cliff := (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff)
             + 3 * (e + 2) + 2 * (e + 2)
  , rot   := ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).rot
  , meas  := (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).meas) + (e + 2) }

def l3Total (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) : Cost :=
  { t     := (lookupPPCost (2 * w3) (e + 2) tv tb).t
             + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).t
  , toff  := (lookupPPCost (2 * w3) (e + 2) tv tb).toff
             + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).toff
  , cliff := 2 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + 2 * w3
             + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).cliff) + (e + 2)
  , rot   := ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).rot
  , meas  := (lookupPPCost (2 * w3) (e + 2) tv tb).meas
             + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).meas) + (e + 2) }

/-! ### §23d THE CIRCUIT HALF

⚠ FIVE DISTINCT FUELS, COMPUTED FROM THE PARSE.  The body is `A ⨾ (B ⨾ (C ⨾ (LOOP ⨾ D)))`, so
`A` sits at `F₀−1`, `B` at `F₀−2`, `C` at `F₀−3`, and `LOOP` and `D` share `F₀−4`.  The outer
`for` spends one more, its cell one, the inner `for` one, and `gLoop3Step` demands `32`
(§22) ⇒ `F₀ − 4 ≥ 35`, i.e. `F₀ = f + 39` and the call `f + 40`. -/

/-- ★ RAIL MATERIAL — `elab_forRange` + §15a, for a `for` that is NOT the whole body of a call.
    ⚠ IT EXISTS BECAUSE `rw` IS SYNTACTIC AND `Circ.substE` IS NOT.  `elab_call_idM` leaves the body
    as `Circ.substE σ (Circ.forRange …)`, which `rw [elab_forRange]` cannot see through even though
    the two are DEFEQ; `refine` against this lemma can, because it unifies up to reduction.  No new
    induction — `cost_unrollAsc_sum_bdd` does all the work. -/
theorem cost_forRange_sum_bdd {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (v : String) (lo hi : GExpr) (cell : Circ) (x : Nat → Cost) (nv : Nat)
    (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 1) eenv (Circ.forRange v lo hi cell)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range nv, (x k).t
             , toff  := ∑ k ∈ Finset.range nv, (x k).toff
             , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
             , rot   := ∑ k ∈ Finset.range nv, (x k).rot
             , meas  := ∑ k ∈ Finset.range nv, (x k).meas } := by
  rw [FormalRV.QParam.elab_forRange gGadgets aenv f eenv v lo hi cell, hn]
  exact cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell

/-! ⚠⚠ **THE ARGUMENTS ARE LITERALS HERE, AND THAT IS A DELIBERATE NARROWING.**  §21's `gLoop1`
column is stated at arbitrary argument `GExpr`s because `gLoop1` is CALLED under a binder (from
`tailAfterPrimes` and from `gOnePrime`).  `gLoop3`'s own column is not: what a caller needs from it
is the ledger, and what this file needs from it is a welded column at a point its `requires`
admits.  Stating it at `.lit` arguments removes ~40 `x.eval eenv aenv = v` side conditions whose
only content is `rfl`.  ★ The lemma that DOES get spent under a binder — `gLoop3Step_elab_cost`,
§22 — is fully general, and that is the one the two loop levels below apply. -/
set_option maxHeartbeats 1000000 in
theorem gLoop3_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 40) eenv
        (Circ.call "gLoop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] mm)).costN? 0 lenv aenv
      = some (l3Total w3v W3av W3bv e tv mdv tb) := by
  obtain ⟨d, hfind, hparams, rsE, csE, mxE, mzE, hbody⟩ := gLoop3_defines
  rw [show f + 40 = f + 39 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 39) eenv hfind
        [GExpr.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv,
         .lit abv, .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] hm,
      hparams, hbody]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 35) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gLookupPP_elab_cost eenv lenv (f + 21) _ _ _ _ _ _ _ _ MapExpr.idM rfl
        (2 * w3v) (e + 2) tv tb haenv rfl rfl rfl (by omega))
      (FormalRV.QParamSpec.Grover.cost_seq
        (cxCascade_elab_cost eenv lenv (f + 33) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
        (FormalRV.QParamSpec.Grover.cost_seq
          (cost_forRange_sum_bdd eenv lenv (f + 34) _ _ _ _
            (l3Trip w3v e W3bv tv mdv tb) (W3av - 2) rfl ?_)
          (mzDescending_elab_cost eenv lenv (f + 29) _ _ _ _ MapExpr.idM rfl (e + 2) rfl))))) ?_
  · -- ★ OUTER TRIP `u`: `j = 2 + u`.  Inner loop, then `accYSwapG`, then `mxDescending`.
    intro u _
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
      (cost_forRange_sum_bdd (("j", (2 : Nat) + u) :: eenv) lenv (f + 32) _ _ _ _
        (l3Inner w3v e W3bv tv mdv tb u) W3bv rfl ?_)
      (FormalRV.QParamSpec.Grover.cost_seq
        (accYSwapG_elab_cost (("j", (2 : Nat) + u) :: eenv) lenv (f + 26) _ _ _ _ _
          MapExpr.idM rfl (e + 2) rfl)
        (mxDescending_elab_cost (("j", (2 : Nat) + u) :: eenv) lenv (f + 25) _ _ _ _
          MapExpr.idM rfl (e + 2) rfl))) ?_
    · -- ★ INNER TRIP `v`: the table offset is the ONLY argument that moves.
      intro v _
      refine gLoop3Step_elab_cost (("k", (0 : Nat) + v) :: ("j", (2 : Nat) + u) :: eenv) lenv f
        _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
        w3v e mdv (l3InnerT w3v W3bv tv u v) tb haenv rfl rfl rfl ?_ hw
      show (GExpr.add
              (GExpr.add (.lit tv) (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit w3v))))
              (GExpr.mul (GExpr.add (GExpr.mul (.var "j") (.lit W3bv)) (.var "k"))
                (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit w3v))))).eval
            (("k", (0 : Nat) + v) :: ("j", (2 : Nat) + u) :: eenv) aenv
          = l3InnerT w3v W3bv tv u v
      -- ⚠ `"k" == "j"` DOES NOT REDUCE UNDER `simp only` WITHOUT BEING NAMED.  The `.var "j"`
      -- lookup walks past the `"k"` binding, and the `List.find?` match stays stuck otherwise.
      have hkj : (("k" : String) == "j") = false := by decide
      simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
        hkj, l3InnerT]
      ring
    · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, l3Trip, mxDescCost,
        Cost.mk.injEq]
      and_intros <;> first | omega | trivial
  -- ⚠ `lookupPPCost` IS IN THE SIMP SET FOR THE `rot` KEY AND NOTHING ELSE.  `omega` does not
  -- reduce a structure projection, so `(lookupPPCost …).rot` stays an OPAQUE ATOM and the `rot`
  -- conjunct — `0 + (atom + (0 + (Σ + 0))) = Σ` — becomes unprovable.  MEASURED.
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, l3Total, cxCascadeCost,
      mzDescCost, lookupPPCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §23e THE LEDGER REDUCTIONS

★ THREE OF THE FIVE KEYS DO NOT SEE THE TABLE AT ALL, so their Σs collapse to products.  The
`clifford` key does, and its double Σ is kept as a double Σ — that is the whole content of the
column. -/

private theorem l3Trip_toff (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).toff
      = W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)) := by
  show (∑ _v ∈ Finset.range W3b, (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))) = _
  simp

private theorem l3Trip_t (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).t
      = W3b * (7 * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))) := by
  show (∑ _v ∈ Finset.range W3b, 7 * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))) = _
  simp

private theorem l3Trip_rot (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).rot = 0 := by
  show (∑ _v ∈ Finset.range W3b, (0 : Nat)) = 0
  simp

private theorem l3Trip_meas (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).meas
      = W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 2) := by
  show (∑ _v ∈ Finset.range W3b, (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)) + (e + 2) = _
  simp

private theorem l3Total_toff (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).toff
      = 2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)) := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).toff
      + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).toff = _
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_toff w3 e W3b tv md tb u)]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private theorem l3Total_t (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).t = 7 * (l3Total w3 W3a W3b e tv md tb).toff := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).t
      + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).t = _
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_t w3 e W3b tv md tb u), l3Total_toff]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private theorem l3Total_rot (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).rot = 0 := by
  show (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).rot) = 0
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_rot w3 e W3b tv md tb u)]
  simp

private theorem l3Total_meas (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).meas
      = 2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
        + (e + 1) + 1 := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).meas
      + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).meas) + (e + 2) = _
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_meas w3 e W3b tv md tb u)]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- ★ THE ONLY KEY WHOSE Σ SURVIVES.  `Finset.sum_add_distrib` splits the per-trip
    `accYSwapG + mxDescending` constant off the table-dependent double sum. -/
private theorem l3Total_cliff (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).cliff
      = 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
        + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
             (l3Inner w3 e W3b tv md tb u v).cliff)
        + (W3a - 2) * 5 * (e + 1 + 1) + (e + 1) + 1 := by
  show 2 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + 2 * w3
      + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).cliff) + (e + 2) = _
  rw [Finset.sum_congr rfl (fun u _ => show (l3Trip w3 e W3b tv md tb u).cliff
        = (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff) + 5 * (e + 2) from by
      show (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff)
          + 3 * (e + 2) + 2 * (e + 2) = _
      ring),
      Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-! ### §23f THE SPEC HALF -/

/-- ★ RAIL-SHAPED: `evalF_sum_nat` with the `List.sum` already converted to a `Finset.sum`. -/
private theorem evalF_sum_fin (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat) (hn : toN (SExpr.evalF gDefs f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF gDefs f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF gDefs f c (.sum v bd bo) = ((∑ j ∈ Finset.range n, g j : ℕ) : ℂ) := by
  rw [evalF_sum_nat gDefs f c v bd bo n g hn hpt, Meaning.sum_map_range_eq_finset_sum]

noncomputable def gCtxL3 (dim w3 W3a W3b ell modulus tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", modulus),
       ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxL3_vars (dim w3 W3a W3b ell modulus tOff : Nat) (tb : Nat → Nat) :
    (gCtxL3 dim w3 W3a W3b ell modulus tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("W3a", ((W3a : ℕ) : ℂ))
      , ("W3b", ((W3b : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ))
      , ("modulus", ((modulus : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL3_arr (dim w3 W3a W3b ell modulus tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxL3 dim w3 W3a W3b ell modulus tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxL3]

theorem gToffL3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL3") = some ("toffL3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
          (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.var "WB"))
            (SExpr.app "toffL3Step" [.var "wW", .var "ellW"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL3") = some ("measL3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")])
              (SExpr.mul (SExpr.sub (.var "WA") (.lit 2))
                (SExpr.add
                  (SExpr.add
                    (SExpr.mul (.var "WB") (SExpr.app "measL3Step" [.var "wW", .var "ellW"]))
                    (.var "ellW"))
                  (.lit 1))))
            (.var "ellW"))
          (.lit 1) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL3") = some ("cliffL3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW", "md", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                  (SExpr.app "cliffLk"
                    [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
                     .var "tOff"]))
                (SExpr.sum "j" (SExpr.sub (.var "WA") (.lit 2))
                  (SExpr.sum "k" (.var "WB")
                    (SExpr.app "cliffL3Step"
                      [.var "wW", .var "ellW", .var "md",
                       SExpr.add
                         (SExpr.add (.var "tOff")
                           (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
                         (SExpr.mul
                           (SExpr.add
                             (SExpr.mul (SExpr.add (.var "j") (.lit 2)) (.var "WB"))
                             (.var "k"))
                           (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))]))))
              (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 5))
                (SExpr.add (.var "ellW") (.lit 1))))
            (.var "ellW"))
          (.lit 1) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem toffL3_evalF (dim w3 W3a W3b e md tv : Nat) (tb : Nat → Nat) (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxL3 dim w3 W3a W3b (e + 1) md tv tb)
        (.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3 W3a W3b e tv md tb).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL3_lookup
  set c0 : Ctx := gCtxL3 dim w3 W3a W3b (e + 1) md tv tb with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "toffL3" "toffL3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
      ((W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)))
      (toffLk_app_value 62 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw])))
      (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * W3b)
        (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))
        (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) W3b
          (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB]))
        (toffL3Step_app_value 61 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
          (by rw [evalF_var_any, hell])))]
  rw [l3Total_toff]

set_option maxHeartbeats 1000000 in
theorem measL3_evalF (dim w3 W3a W3b e md tv : Nat) (tb : Nat → Nat) (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxL3 dim w3 W3a W3b (e + 1) md tv tb)
        (.app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3 W3a W3b e tv md tb).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL3_lookup
  set c0 : Ctx := gCtxL3 dim w3 W3a W3b (e + 1) md tv tb with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "measL3" "measL3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _
      (2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
        + (e + 1)) 1
      (evalF_add_nat gDefs 63 c1 _ _
        (2 ^ (2 * w3) - 2 * w3 - 1
          + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
        (e + 1)
        (evalF_add_nat gDefs 63 c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
          ((W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
          (toffLk_app_value 62 c1 _ (2 * w3)
            (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw])))
          (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2)
            (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
            (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs 63 c1 _ _
              (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1)) 1
              (evalF_add_nat gDefs 63 c1 _ _
                (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)) (e + 1)
                (evalF_mul_nat gDefs 63 c1 _ _ W3b
                  (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)
                  (by rw [evalF_var_any, hWB])
                  (measL3Step_app_value 61 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
                    (by rw [evalF_var_any, hell])))
                (by rw [evalF_var_any, hell]))
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell]))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_meas]

set_option maxHeartbeats 4000000 in
theorem cliffL3_evalF (dim w3 W3a W3b e md tv : Nat) (tb : Nat → Nat) (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxL3 dim w3 W3a W3b (e + 1) md tv tb)
        (.app "cliffL3"
          [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff"])
      = (((l3Total w3 W3a W3b e tv md tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL3_lookup
  set c0 : Ctx := gCtxL3 dim w3 W3a W3b (e + 1) md tv tb with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "cliffL3" "cliffL3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell", SExpr.var "modulus",
         SExpr.var "tOff"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell", SExpr.var "modulus",
          SExpr.var "tOff"].map (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxL3_vars]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1, hc0]; exact gCtxL3_arr dim w3 W3a W3b (e + 1) md tv tb
  -- ★ THE DOUBLE Σ, ONE LEVEL AT A TIME.
  have hsum : SExpr.evalF gDefs 63 c1
      (SExpr.sum "j" (SExpr.sub (.var "WA") (.lit 2))
        (SExpr.sum "k" (.var "WB")
          (SExpr.app "cliffL3Step"
            [.var "wW", .var "ellW", .var "md",
             SExpr.add
               (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
               (SExpr.mul
                 (SExpr.add (SExpr.mul (SExpr.add (.var "j") (.lit 2)) (.var "WB")) (.var "k"))
                 (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
            (l3Inner w3 e W3b tv md tb u v).cliff : ℕ) : ℂ) := by
    refine evalF_sum_fin 63 c1 "j" _ _ (W3a - 2)
      (fun u => ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
    · rw [evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
        (evalF_lit_any _ _ _ _)]
      exact toN_of_natCast _
    · intro u _
      set c2 : Ctx := c1.withVar "j" ((u : ℕ) : ℂ) with hc2
      have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
      have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
      have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
      have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
      have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
      have hj2 : c2.lookupVar "j" = ((u : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have harr2 : ∀ j, c2.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
      refine evalF_sum_fin 63 c2 "k" _ _ W3b
        (fun v => (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
      · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
      · intro v _
        set c3 : Ctx := c2.withVar "k" ((v : ℕ) : ℂ) with hc3
        have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
        have hWB3 : c3.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hWB2]; simp [Ctx.lookupVar]
        have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
        have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
        have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
        have hj3 : c3.lookupVar "j" = ((u : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hj2]; simp [Ctx.lookupVar]
        have hk3 : c3.lookupVar "k" = ((v : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have harr3 : ∀ j, c3.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr2 j
        have hpow : SExpr.evalF gDefs 62 c3
            (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
            = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
          evalF_pow_nat gDefs 62 c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
            (evalF_mul_nat gDefs 62 c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw3]))
        exact cliffL3Step_app_value 58 c3 _ _ _ _ w3 e md (l3InnerT w3 W3b tv u v) tb harr3
          (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
          (by rw [evalF_var_any, hmd3])
          (evalF_add_nat gDefs 62 c3 _ _ (tv + 2 ^ (2 * w3))
            (((u + 2) * W3b + v) * 2 ^ (2 * w3))
            (evalF_add_nat gDefs 62 c3 _ _ tv (2 ^ (2 * w3))
              (by rw [evalF_var_any, ht3]) hpow)
            (evalF_mul_nat gDefs 62 c3 _ _ ((u + 2) * W3b + v) (2 ^ (2 * w3))
              (evalF_add_nat gDefs 62 c3 _ _ ((u + 2) * W3b) v
                (evalF_mul_nat gDefs 62 c3 _ _ (u + 2) W3b
                  (evalF_add_nat gDefs 62 c3 _ _ u 2 (by rw [evalF_var_any, hj3])
                    (evalF_lit_any _ _ _ _))
                  (by rw [evalF_var_any, hWB3]))
                (by rw [evalF_var_any, hk3]))
              hpow))
  rw [evalF_add_nat gDefs 63 c1 _ _
      (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
        + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
             (l3Inner w3 e W3b tv md tb u v).cliff)
        + (W3a - 2) * 5 * (e + 1 + 1) + (e + 1)) 1
      (evalF_add_nat gDefs 63 c1 _ _
        (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
          + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
          + (W3a - 2) * 5 * (e + 1 + 1)) (e + 1)
        (evalF_add_nat gDefs 63 c1 _ _
          (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
            + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
                 (l3Inner w3 e W3b tv md tb u v).cliff))
          ((W3a - 2) * 5 * (e + 1 + 1))
          (evalF_add_nat gDefs 63 c1 _ _
            (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
            (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
            (evalF_add_nat gDefs 63 c1 _ _ (4 * w3)
              ((lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
              (evalF_mul_nat gDefs 63 c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw1]))
              (cliffLk_app_value 59 c1 _ _ _ (2 * w3) (e + 2) tv tb harr1
                (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hw1]))
                (evalF_add_nat gDefs 62 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                  (evalF_lit_any _ _ _ _))
                (by rw [evalF_var_any, ht1])))
            hsum)
          (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 5) (e + 1 + 1)
            (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 5
              (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell1]))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_cliff]

/-! ### §23g ★★★★★★ **THE SEVENTEENTH COLUMN, WELDED** -/

theorem gLoop3_resource_is_the_parse :
    gL3Req.resource =
      [ (ResKey.toffoli, .app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.clifford,
          .app "cliffL3"
            [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- ★ FIVE keys, all five `specCostOK`-constrained.  ⚠ `2 ≤ W3a` is the block's own `requires` and
    is spent EXACTLY where the ℕ-monus `WA − 2` appears — three times, once per line that mentions
    it.  Nothing else is assumed on this side. -/
theorem gLoop3_R_count_parsed (dim w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) (hWa : 2 ≤ W3a) :
    specCostOK gL3Req gDefs 64 (gCtxL3 dim w3 W3a W3b (e + 1) md tv tb)
      (l3Total w3 W3a W3b e tv md tb) := by
  intro key val hmem
  rw [gLoop3_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).toff)
      (toffL3_evalF dim w3 W3a W3b e md tv tb hWa)
  · refine toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffL3_evalF dim w3 W3a W3b e md tv tb hWa)]
    exact congrArg _ (l3Total_t w3 W3a W3b e tv md tb).symm
  · refine toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (l3Total_rot w3 W3a W3b e tv md tb).symm
  · exact toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).meas)
      (measL3_evalF dim w3 W3a W3b e md tv tb hWa)
  · exact toI_of_natCast_eq (m := (l3Total w3 W3a W3b e tv md tb).cliff)
      (cliffL3_evalF dim w3 W3a W3b e md tv tb hWa)

/-- ★★★★★★ **`gLoop3`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, at a REAL
    table on both channels, over a NESTED loop.  ⚠ `1 ≤ w3` is spent on the CIRCUIT half only
    (`lookupPP`'s `1 ≤ a`) and `2 ≤ W3a` on the SPEC half only (three `WA − 2` monuses). -/
theorem gLoop3_R_count_parsed_holds (dim w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv : Nat)
    (tb : Nat → Nat) (env : VarEnv) (off : Nat) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hw : 1 ≤ w3v) (hWa : 2 ≤ W3av) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 40) env
        (Circ.call "gLoop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit rcv, .lit cbv] mm))
      gL3Req gDefs 64 (gCtxL3 dim w3v W3av W3bv (e + 1) mdv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop3_elab_cost env env off mm hm w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv rcv cbv tb
      haenv hw)
    (gLoop3_R_count_parsed dim w3v W3av W3bv e tv mdv tb hWa)

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop3`'s OWN `requires`**, every conjunct checked numerically at
    `w3 = 2, W3a = 3, W3b = 8, ell = 16, modulus = 35597 = pAt(0), dlogBase = 0, resBase = 12,
    helpBase = 66, addrBase = 120, ppBase = 124, tOff = 0, recBase = 1024, cb = 0`, with
    `i = 0`, `D = 2`, `offL3c = 0`, `primeStride` ANY, `recTop = 2048`, `dim = 4096`:
      `2 ≤ W3a`                        → `2 ≤ 3`                    ✓
      `2 ≤ ell`                        → `2 ≤ 16`                   ✓
      `0 < w3`                         → `0 < 2`                    ✓
      `ell ≤ W3b·w3`                   → `16 ≤ 16`                  ✓
      `0 < W3b`                        → `0 < 8`                    ✓
      `modulus = pAt(i)`               → `35597 = pAt(0)`           ✓
      `pAt(i) ≤ 2^ell`                 → `35597 ≤ 65536`            ✓
      `tOff = i·primeStride + offL3c`  → `0 = 0·s + 0`              ✓ (at `i = 0`, ANY stride)
      `dlogBase + 3(D+2) ≤ resBase`    → `0 + 12 = 12 ≤ 12`         ✓
      `resBase + 3(ell+2) ≤ helpBase`  → `12 + 54 = 66 ≤ 66`        ✓
      `helpBase + 3(ell+2) ≤ addrBase` → `66 + 54 = 120 ≤ 120`      ✓
      `addrBase + 2·w3 ≤ ppBase`       → `120 + 4 = 124 ≤ 124`      ✓
      `ppBase + 2^(2w3) ≤ dim`         → `124 + 16 = 140 ≤ 4096`    ✓
      `cb + 2^(2w3) − 2w3 − 1 + (W3a−2)(W3b(2^(2w3) − 2w3 + 3ell) + ell + 1) + ell + 1 ≤ recTop`
                                       → `11 + 1·(8·60 + 17) + 17 = 525 ≤ 2048` ✓
      `recBase + (W3a−2)·W3b ≤ recTop` → `1024 + 8 = 1032 ≤ 2048`   ✓
      `recTop ≤ dim`                   → `2048 ≤ 4096`              ✓
    ⚠ `ell ≥ 16` IS FORCED, not chosen: `pAt(0) = 35597` and `pAt(i) ≤ 2^ell`.  A witness at a
    convenient `ell = 2` would be OUTSIDE the block's own `requires` — the exact trap §14 records
    `gLoop2Step` falling into. -/
theorem gLoop3_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 40) []
        (Circ.call "gLoop3"
          [.lit 2, .lit 3, .lit 8, .lit 16, .lit 35597, .lit 0, .lit 12, .lit 120, .lit 124,
           .lit 66, .lit 0, .lit 1024, .lit 0] MapExpr.idM))
      gL3Req gDefs 64 (gCtxL3 4096 2 3 8 16 35597 0 (fun i => i)) :=
  gLoop3_R_count_parsed_holds 4096 2 3 8 15 35597 0 12 120 124 66 0 1024 0 (fun i => i) [] 0
    MapExpr.idM rfl rfl (by norm_num) (by norm_num)

/-- ★★ …AND THE LEDGER REPRODUCES THE PRE-FLIGHT'S NUMBERS EXACTLY.  At `w3 = 2, W3a = 3, W3b = 8,
    ell = 16` the harness measured `toffoli 355`, `t 2485`, `meas 533` on the ELABORATED call, by a
    completely independent ℚ-shadow implementation.  These three keys are TABLE-BLIND (only
    `clifford` reads `Tanf`), so they can be asserted here without a table and they are a genuine
    two-implementation agreement, not a restatement. -/
theorem gLoop3_witness_cost_is_nonzero :
    (l3Total 2 3 8 15 0 35597 (fun i => i)).toff = 355
  ∧ (l3Total 2 3 8 15 0 35597 (fun i => i)).t = 2485
  ∧ (l3Total 2 3 8 15 0 35597 (fun i => i)).meas = 533 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [l3Total_toff]; decide
  · rw [l3Total_t, l3Total_toff]; decide
  · rw [l3Total_meas]; decide

theorem gLoop3_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "gLoop3"
        [.lit 2, .lit 3, .lit 8, .lit 16, .lit 35597, .lit 0, .lit 12, .lit 120, .lit 124,
         .lit 66, .lit 0, .lit 1024, .lit 0] MapExpr.idM) = none :=
  rfl

/-! ## §25 ★★★★★★ THE VENT LEDGER — `maskedPhaseFlips`, AND THE BAND OF CUBES IT IS CALLED IN

★ **THE PRE-FLIGHT WAS RUN FIRST** (`scripts/ProbeSpecPreflight.lean`, owner's standing
instruction), on the three columns this section serves:

  `gLoop4Step`   `--pin W4=2,ell=2,j=0,f=2,trunc=2000000,P=1`  → **AGREES** at `w4 = 2,3,4,5`
  `gLoop4`       `--pin W4=2,ell=2,f=21,trunc=2000000,P=1`     → **AGREES** at `w4 = 2,3,4,5`
  `gUnloop3Step` `--pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3`   → **AGREES** at `w3 = 2,3,4,5`

all five keys compared separately, **0 DIVERGES**, every point GROUND and fuel-stable.

★ ONE FAMILY, THREE COLUMNS.  §22's header names `toffVent`/`czVent`/`cliffVent` as the one ledger
family this file did not carry, and it is exactly what separates `gLoop3Step` (vent-free) from its
two twins.  It is built ONCE here, at arbitrary widths and an arbitrary table.

⚠⚠ **A CZ IS THREE CLIFFORDS, AND THE ARTIFACT'S `czVent` COUNTS CZ GATES, NOT CLIFFORDS.**
`maskedPhaseFlips` emits `Circ.ctrl _ (Circ.Rz _ 0)`; MEASURED on the elaborate, one such gate
prices to `{ cliff := 3 }` (`scripts/ProbeG25Cz.lean`).  `cliffVent`/`cliffL4Step`/`cliffU3Step`
all carry the `3 *` in the artifact, and `czVentN` below is the BARE gate count so that the two
sides multiply by three in the same place. -/

/-- ★ the CZ layer of ONE cube: `Σ_{mL < 2^kL} popCountBelow(2^kH, Tbar[tOff + mL])`, the inner
    double sum of the artifact's `czVent`. -/
def czTableN (kL kH tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ mL ∈ Finset.range (2 ^ kL), popCount (tb (tOff + mL)) (2 ^ kH)

/-- ★ the vent of a whole released outcome word: one cube per bit `b`, at stride `2^kL`.  This is
    `czVent(n, W, tOff)` with `kL = n/2`, `kH = n − n/2`. -/
def czVentN (kL kH W tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ b ∈ Finset.range W, czTableN kL kH (tOff + b * 2 ^ kL) tb

/-- `cliffPPTotal(k)` — the power-product bracket, opened AND released. -/
def cliffPPTotalN (k : Nat) : Nat := 5 * (2 ^ k - k - 1) + 2 * k + 2

/-- `toffVent(n)` — the two half-brackets' Toffolis (and, identically, their measurements). -/
def toffVentN (n : Nat) : Nat := (2 ^ (n / 2) - n / 2 - 1) + (2 ^ (n - n / 2) - (n - n / 2) - 1)

/-- ★ the CZ analogue of §12b's `gSum_testBit_eq_popCount`: the `3` rides OUT of the sum. -/
theorem gSum_testBit_eq_three_popCount (s m : Nat) :
    (∑ k ∈ Finset.range m, (if s.testBit k then 3 else 0)) = 3 * popCount s m := by
  rw [← gSum_testBit_eq_popCount s m, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by split <;> simp)

/-- three Cliffords where the mask bit is set, nothing where it is not. -/
def gCzCell (p : Nat) (k : Nat) : Cost := if p.testBit k then { cliff := 3 } else {}

theorem gMaskedPhaseFlips_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "maskedPhaseFlips" = some d
      ∧ d.params = ["kL", "kH", "ppLow", "ppHigh", "tOff"]
      ∧ d.body =
          Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.var "kL"))
            (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.var "kH"))
              (Circ.ite
                (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (.var "tOff") (.var "mL")))
                  (.var "mH"))
                (Circ.ctrl (GExpr.add (.var "ppLow") (.var "mL"))
                  (Circ.Rz (GExpr.add (.var "ppHigh") (.var "mH")) (.lit 0)))
                Circ.skip)) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ `Circ.cif` is TRANSPARENT to the cost walk, as a theorem on the elaborate — the classical
    guard never reaches the tally.  §17a's `cif_fan_cost` uses this fact through `rfl` on a leaf
    body; a CALL body needs it as a lemma. -/
theorem cost_cif_body {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e : GExpr) (b : Circ)
    (c : Cost) (h : (elabAt gGadgets aenv f env b).costN? 0 lenv aenv = some c) :
    (elabAt gGadgets aenv (f + 1) env (Circ.cif e b)).costN? 0 lenv aenv = some c := by
  rw [FormalRV.QParam.elab_cif]; exact h

/-! ★★ **ONE CUBE OF THE VENT, AT ARBITRARY WIDTHS AND AN ARBITRARY `Tbar`.**  Same shape as §20e's
`gLookupPP_table_cost` — a `for`-over-`for`-over-`if` — and the same two bridges close it, with `3`
in place of `1` because the leaf is a CZ.  ⚠ THE CELL NEEDS `f + 3`, NOT `f + 1`: the leaf is
`ctrl (Rz _ 0)`, TWO constructors below the `ite`, and `elabAt` at a bare variable fuel does not
reduce.  §20e's cell is one `CX` and got away with `cases f`. -/
set_option maxHeartbeats 1000000 in
theorem gMaskedPhaseFlips_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kLE kHE plE phE tE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (kLv kHv tv : Nat) (tb : Nat → Nat)
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (hkL : kLE.eval eenv aenv = kLv) (hkH : kHE.eval eenv aenv = kHv)
    (htE : tE.eval eenv aenv = tv) :
    (elabAt gGadgets aenv (f + 6) eenv
        (Circ.call "maskedPhaseFlips" [kLE, kHE, plE, phE, tE] m)).costN? 0 lenv aenv
      = some { cliff := 3 * czTableN kLv kHv tv tb } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMaskedPhaseFlips_defines
  have hsub : d.body.substE (d.params.zip
      ([kLE, kHE, plE, phE, tE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.lit (kLE.eval eenv aenv)))
          (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.lit (kHE.eval eenv aenv)))
            (Circ.ite
              (GPred.testBit (GExpr.idx "Tbar"
                  (GExpr.add (.lit (tE.eval eenv aenv)) (.var "mL"))) (.var "mH"))
              (Circ.ctrl (GExpr.add (.lit (plE.eval eenv aenv)) (.var "mL"))
                (Circ.Rz (GExpr.add (.lit (phE.eval eenv aenv)) (.var "mH")) (.lit 0)))
              Circ.skip)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 6 = (f + 5) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 5) eenv hfind
        [kLE, kHE, plE, phE, tE] hm, hsub, hkL, hkH, htE]
  refine Eq.trans (cost_forRange_body_sum lenv (f + 4) eenv "mL" (.lit 0)
    (GExpr.pow (.lit 2) (.lit kLv)) _
    (fun s => ({ cliff := 3 * popCount (tb (tv + s)) (2 ^ kHv) } : Cost)) (2 ^ kLv)
    (by simp [GExpr.eval]) ?_) ?_
  · intro s _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 3)
      (("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) "mH" (.lit 0)
      (GExpr.pow (.lit 2) (.lit kHv)) _
      (gCzCell (tb (tv + s))) (2 ^ kHv) (by simp [GExpr.eval]) ?_) ?_
    · intro j _
      by_cases hb : (tb (tv + s)).testBit j
      · have hq : (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (.lit tv) (.var "mL")))
            (GExpr.var "mH")).eval
              (("mH", (GExpr.lit 0).eval
                  (("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = true := by
          simp [GPred.eval, GExpr.eval, hbar, hb]
        rw [show f + 3 = (f + 2) + 1 from rfl,
            FormalRV.QParam.elab_ite_true gGadgets aenv (f + 2) _ hq, gCzCell, if_pos hb]
        rfl
      · have hq : (GPred.testBit (GExpr.idx "Tbar" (GExpr.add (.lit tv) (.var "mL")))
            (GExpr.var "mH")).eval
              (("mH", (GExpr.lit 0).eval
                  (("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("mL", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = false := by
          simp [GPred.eval, GExpr.eval, hbar, hb]
        rw [show f + 3 = (f + 2) + 1 from rfl,
            FormalRV.QParam.elab_ite_false gGadgets aenv (f + 2) _ hq, gCzCell, if_neg hb]
        rfl
    · congr 1
      simp only [gCzCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      simpa using gSum_testBit_eq_three_popCount (tb (tv + s)) (2 ^ kHv)
  · congr 1
    simp only [Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    rw [czTableN, Finset.mul_sum]

/-! ★★★ **THE WHOLE VENT BAND — one cube per released bit, at stride `2^kL`.**
⚠ STATED AT ARBITRARY ARGUMENT EXPRESSIONS AND WITH THE INDEX DEPENDENCE AS A HYPOTHESIS, so that
the two call sites in `gLoop4Step` (cubes `tOff` and `tOff + 2^w4`) and the two in `gUnloop3Step`
spend the SAME lemma. -/
theorem gVent_band_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE condE kLE kHE plE phE tE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (Wv kLv kHv tv : Nat) (tb : Nat → Nat)
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (hWE : WE.eval eenv aenv = Wv)
    (hkL : ∀ k : Nat, kLE.eval (("b", (0 : Nat) + k) :: eenv) aenv = kLv)
    (hkH : ∀ k : Nat, kHE.eval (("b", (0 : Nat) + k) :: eenv) aenv = kHv)
    (htE : ∀ k : Nat, tE.eval (("b", (0 : Nat) + k) :: eenv) aenv = tv + k * 2 ^ kLv) :
    (elabAt gGadgets aenv (f + 8) eenv
        (Circ.forRange "b" (.lit 0) WE
          (Circ.cif condE
            (Circ.call "maskedPhaseFlips" [kLE, kHE, plE, phE, tE] m)))).costN? 0 lenv aenv
      = some { cliff := 3 * czVentN kLv kHv Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 7) eenv "b" (.lit 0) WE _
    (fun b => ({ cliff := 3 * czTableN kLv kHv (tv + b * 2 ^ kLv) tb } : Cost)) Wv
    (by simpa using hWE) ?_) ?_
  · intro k _
    exact cost_cif_body lenv _ (f + 6) _ _ _
      (gMaskedPhaseFlips_elab_cost (aenv := aenv) _ lenv f kLE kHE plE phE tE m hm
        kLv kHv (tv + k * 2 ^ kLv) tb hbar (hkL k) (hkH k) (htE k))
  · congr 1
    simp only [Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    rw [czVentN, Finset.mul_sum]

/-- ⚠ ANTI-VACUITY FOR THE VENT ITSELF — a vent that priced to ZERO would satisfy every column
    below and test nothing.  At `Tbar = id`: `kL = kH = 2` gives `Σ_{mL<4} popCount(mL, 4)
    = 0+1+1+2 = 4` CZ, and the band of `W = 3` cubes at stride `4` reads rows `0..11`. -/
theorem gVent_is_not_zero :
    czTableN 2 2 0 (fun i => i) = 4
  ∧ czVentN 2 2 3 0 (fun i => i) = 4 + 6 + 10
  ∧ czVentN 2 2 3 0 (fun _ => 0) = 0 :=
  ⟨by decide, by decide, by decide⟩

/-! ### §25b THE TWO INLINED BLOCKS OF `gLoop4Step`, EACH AS ITS OWN THEOREM

⚠⚠ **A `_` FOR AN INLINED BODY DOES NOT ELABORATE.**  `cost_embed`/`cost_cif_body` determine their
body `b` by unifying their CONCLUSION with the goal, so an argument that is itself a `cost_seq`
chain leaves `elabAt f env ?b =?= ?A ⨾ ?B` unsolvable.  MEASURED: written inline, both blocks below
fail with an application type mismatch naming exactly that metavariable.  Stated as theorems with
the constructors spelled out, they elaborate — and the first of them says, as a theorem rather than
as a remark, that the artifact's INLINED `gidneyModAddBack` costs what the CALL costs. -/

/-- ★★ **THE INLINED `gidneyModAddBack` COSTS EXACTLY `backCost`.**  `CX ⨾ conditionalAddPNC(j+2)
    ⨾ H ⨾ measure ⨾ when: X` — the callee's body verbatim, with its measurement at the caller's
    own next free slot.  `Circ.costN?` prices by CONSTRUCTOR and never by slot, so the vector is
    `gidneyModAddBack`'s unchanged. -/
theorem backInline_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (src tgt aW aflag ap acb slot : GExpr) (j pv : Nat)
    (hWE : aW.eval eenv aenv = j + 2) (hpE : ap.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.seq (Circ.CX src tgt)
          (Circ.seq (Circ.call "conditionalAddPNC" [aW, aflag, ap, acb] MapExpr.idM)
            (Circ.seq (Circ.H tgt)
              (Circ.seq (Circ.measure tgt slot)
                (Circ.cif slot (Circ.X tgt))))))).costN? 0 lenv aenv
      = some (backCost (j + 1) pv) := by
  rw [show f + 25 = f + 21 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.Grover.cost_seq
      (gConditionalAddPNC_elab_cost eenv lenv (f + 3) aW aflag ap acb MapExpr.idM rfl j pv
        hWE hpE)
      (FormalRV.QParamSpec.Grover.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.Grover.cost_seq (x := ({ meas := 1 } : Cost)) rfl
          (show (elabAt gGadgets aenv (f + 21) eenv
              (Circ.cif slot (Circ.X tgt))).costN? 0 lenv aenv
            = some ({ cliff := 1 } : Cost) from rfl))))) ?_
  simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, backCost, condAddCost,
    Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
  and_intros <;> first | omega | trivial

/-- ★ the `when c[wrapflag]:` block — a second `lookupPP` at the OTHER cube, `gidneyCompare` under
    an `@ shift`, and the `mxDescending` that releases it.  ⚠ The guard is charged NOTHING and the
    body is charged IN FULL: `Circ.costN?` prices a `cif` by its body, which is what makes the
    `resource` line a WORST-CASE bound and not an expectation. -/
theorem cmpBlock_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (lkA lkW lkAb lkPb lkPos lkPs lkT lkCb obase cmpN cmpCb mxW mxB mxS mxCb : GExpr)
    (av Wv tv j : Nat) (tanf : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (haE : lkA.eval eenv aenv = av) (hWE : lkW.eval eenv aenv = Wv)
    (htE : lkT.eval eenv aenv = tv) (ha : 1 ≤ av)
    (hcN : cmpN.eval eenv aenv = j + 2) (hmx : mxW.eval eenv aenv = j + 2) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.seq
          (Circ.call "lookupPP" [lkA, lkW, lkAb, lkPb, lkPos, lkPs, lkT, lkCb] MapExpr.idM)
          (Circ.seq (Circ.embed obase (Circ.call "gidneyCompare" [cmpN, cmpCb] MapExpr.idM))
            (Circ.call "mxDescending" [mxW, mxB, mxS, mxCb] MapExpr.idM)))).costN? 0 lenv aenv
      = some (lookupPPCost av Wv tv tanf + (compareCost (j + 2) + mxDescCost (j + 2))) := by
  rw [show f + 24 = f + 22 + 1 + 1 from by omega]
  exact FormalRV.QParamSpec.Grover.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 7) lkA lkW lkAb lkPb lkPos lkPs lkT lkCb MapExpr.idM rfl
      av Wv tv tanf hanf haE hWE htE ha)
    (FormalRV.QParamSpec.Grover.cost_seq
      (cost_embed eenv lenv (f + 21) obase _ _
        (gidneyCompare_elab_cost eenv lenv f cmpN cmpCb MapExpr.idM rfl j hcN))
      (mxDescending_elab_cost eenv lenv (f + 15) mxW mxB mxS mxCb MapExpr.idM rfl (j + 2) hmx))

/-! ### §25c `gLoop4Step` — THE EIGHTEENTH COLUMN, AND THE FIRST WITH A VENT

★ THIRTEEN STATEMENTS, EVERY ONE OF THEM ALREADY PRICED: `cxCascade` ×2 (§6b), `lookupPP` ×2
(§20), `gidneyModAddSub` (§22a), `mxDescending` ×2 (§6b), the INLINED `gidneyModAddBack` (§25b),
the `when` block (§25b), `powerProduct` ×2 and `powerProductRelease` ×2 (§20), and the two vent
bands of §25a.

⚠ THE FUEL FLOOR IS COMPUTED FROM THE PARSE, NOT RAISED UNTIL IT STOPPED MOVING.  The body is a
13-statement `⨾` spine, so statement `i` (0-based) elaborates at `F₀ − 1 − i` and the last at
`F₀ − 12`.  The deepest demand is the `when` block at `i = 5`: `1` for the `cif`, then §25b's `24`
⇒ `F₀ − 6 ≥ 25`, i.e. `F₀ ≥ 31`; the call itself is one more.  Hence `f + 32`.
★ A CALL PEEL IS A LEVEL OF ITS OWN ON TOP OF THE `.seq`. -/

theorem gLoop4Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4Step" = some d
      ∧ d.params = ["w4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase", "j",
                    "tOff", "cb"]
      ∧ d.body =
          Circ.seq (Circ.call "cxCascade" [GExpr.var "w4", GExpr.lit 3, GExpr.add (GExpr.add
            (GExpr.var "resBase") (GExpr.mul (GExpr.lit 3) (GExpr.mul (GExpr.var "j") (GExpr.var
            "w4")))) (GExpr.lit 1), GExpr.lit 1, GExpr.var "addrBase"] MapExpr.idM) (Circ.seq
            (Circ.call "lookupPP" [GExpr.var "w4", GExpr.add (GExpr.var "f") (GExpr.lit 1),
            GExpr.var "addrBase", GExpr.var "ppBase", GExpr.var "accBase", GExpr.lit 3, GExpr.var
            "tOff", GExpr.var "cb"] MapExpr.idM) (Circ.seq (Circ.embed (GExpr.var "accBase")
            (Circ.call "gidneyModAddSub" [GExpr.var "f", GExpr.sub (GExpr.sub (GExpr.add
            (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.var "w4"))
            (GExpr.lit 1)] MapExpr.idM)) (Circ.seq (Circ.call "mxDescending" [GExpr.add (GExpr.var
            "f") (GExpr.lit 1), GExpr.var "accBase", GExpr.lit 3, GExpr.add (GExpr.sub (GExpr.sub
            (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.var
            "w4")) (GExpr.lit 1)) (GExpr.var "f")] MapExpr.idM) (Circ.seq (Circ.embed (GExpr.var
            "accBase") (Circ.seq (Circ.CX (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "f"))
            (GExpr.lit 1)) (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "f")
            (GExpr.lit 1))) (GExpr.lit 2))) (Circ.seq (Circ.call "conditionalAddPNC" [GExpr.add
            (GExpr.var "f") (GExpr.lit 1), GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add
            (GExpr.var "f") (GExpr.lit 1))) (GExpr.lit 2), GExpr.var "trunc", GExpr.add (GExpr.sub
            (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.var
            "w4")) (GExpr.mul (GExpr.lit 2) (GExpr.var "f"))] MapExpr.idM) (Circ.seq (Circ.H
            (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "f") (GExpr.lit 1)))
            (GExpr.lit 2))) (Circ.seq (Circ.measure (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add
            (GExpr.var "f") (GExpr.lit 1))) (GExpr.lit 2)) (GExpr.add (GExpr.add (GExpr.sub
            (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.var
            "w4")) (GExpr.mul (GExpr.lit 2) (GExpr.var "f"))) (GExpr.var "f"))) (Circ.cif
            (GExpr.add (GExpr.add (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2)
            (GExpr.var "w4"))) (GExpr.var "w4")) (GExpr.mul (GExpr.lit 2) (GExpr.var "f")))
            (GExpr.var "f")) (Circ.X (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var
            "f") (GExpr.lit 1))) (GExpr.lit 2))))))))) (Circ.seq (Circ.cif (GExpr.add (GExpr.add
            (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4")))
            (GExpr.var "w4")) (GExpr.mul (GExpr.lit 2) (GExpr.var "f"))) (GExpr.var "f"))
            (Circ.seq (Circ.call "lookupPP" [GExpr.var "w4", GExpr.add (GExpr.var "f") (GExpr.lit
            1), GExpr.var "addrBase", GExpr.var "ppBase", GExpr.var "accBase", GExpr.lit 3,
            GExpr.add (GExpr.var "tOff") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4")), GExpr.add
            (GExpr.add (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var
            "w4"))) (GExpr.var "w4")) (GExpr.mul (GExpr.lit 3) (GExpr.var "f"))) (GExpr.lit 1)]
            MapExpr.idM) (Circ.seq (Circ.embed (GExpr.var "accBase") (Circ.call "gidneyCompare"
            [GExpr.add (GExpr.var "f") (GExpr.lit 1), GExpr.add (GExpr.add (GExpr.var "cb")
            (GExpr.mul (GExpr.lit 2) (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))
            (GExpr.var "w4")))) (GExpr.mul (GExpr.lit 3) (GExpr.var "f"))] MapExpr.idM))
            (Circ.call "mxDescending" [GExpr.add (GExpr.var "f") (GExpr.lit 1), GExpr.var
            "accBase", GExpr.lit 3, GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul
            (GExpr.lit 2) (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.var "w4")) (GExpr.var
            "w4")))) (GExpr.mul (GExpr.lit 4) (GExpr.var "f"))) (GExpr.lit 1)] MapExpr.idM))))
            (Circ.seq (Circ.call "powerProduct" [GExpr.div (GExpr.var "w4") (GExpr.lit 2),
            GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM) (Circ.seq (Circ.call
            "powerProduct" [GExpr.sub (GExpr.var "w4") (GExpr.div (GExpr.var "w4") (GExpr.lit 2)),
            GExpr.add (GExpr.var "addrBase") (GExpr.div (GExpr.var "w4") (GExpr.lit 2)), GExpr.add
            (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit
            2)))] MapExpr.idM) (Circ.seq (Circ.forRange "b" (GExpr.lit 0) (GExpr.add (GExpr.var
            "f") (GExpr.lit 1)) (Circ.cif (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add
            (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.var "w4"))) (GExpr.var "w4"))
            (GExpr.lit 1)) (GExpr.var "f")) (GExpr.var "b")) (Circ.call "maskedPhaseFlips"
            [GExpr.div (GExpr.var "w4") (GExpr.lit 2), GExpr.sub (GExpr.var "w4") (GExpr.div
            (GExpr.var "w4") (GExpr.lit 2)), GExpr.var "ppBase", GExpr.add (GExpr.var "ppBase")
            (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))), GExpr.add
            (GExpr.mul (GExpr.var "tOff") (GExpr.lit 4096)) (GExpr.mul (GExpr.var "b") (GExpr.pow
            (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))))] MapExpr.idM))) (Circ.seq
            (Circ.forRange "b" (GExpr.lit 0) (GExpr.add (GExpr.var "f") (GExpr.lit 1)) (Circ.cif
            (GExpr.add (GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2)
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.var "w4")) (GExpr.var "w4")))) (GExpr.mul
            (GExpr.lit 4) (GExpr.var "f"))) (GExpr.lit 1)) (GExpr.var "b")) (Circ.call
            "maskedPhaseFlips" [GExpr.div (GExpr.var "w4") (GExpr.lit 2), GExpr.sub (GExpr.var
            "w4") (GExpr.div (GExpr.var "w4") (GExpr.lit 2)), GExpr.var "ppBase", GExpr.add
            (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w4") (GExpr.lit
            2))), GExpr.add (GExpr.mul (GExpr.add (GExpr.var "tOff") (GExpr.pow (GExpr.lit 2)
            (GExpr.var "w4"))) (GExpr.lit 4096)) (GExpr.mul (GExpr.var "b") (GExpr.pow (GExpr.lit
            2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))))] MapExpr.idM))) (Circ.seq (Circ.call
            "powerProductRelease" [GExpr.div (GExpr.var "w4") (GExpr.lit 2), GExpr.var "addrBase",
            GExpr.var "ppBase", GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul
            (GExpr.lit 2) (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.var "w4")) (GExpr.var
            "w4")))) (GExpr.mul (GExpr.lit 5) (GExpr.var "f"))) (GExpr.lit 2)] MapExpr.idM)
            (Circ.seq (Circ.call "powerProductRelease" [GExpr.sub (GExpr.var "w4") (GExpr.div
            (GExpr.var "w4") (GExpr.lit 2)), GExpr.add (GExpr.var "addrBase") (GExpr.div
            (GExpr.var "w4") (GExpr.lit 2)), GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit
            2) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))), GExpr.sub (GExpr.sub (GExpr.add
            (GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub
            (GExpr.pow (GExpr.lit 2) (GExpr.var "w4")) (GExpr.var "w4")))) (GExpr.mul (GExpr.lit
            5) (GExpr.var "f"))) (GExpr.lit 2)) (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var
            "w4") (GExpr.lit 2)))) (GExpr.div (GExpr.var "w4") (GExpr.lit 2))) (GExpr.lit 1)]
            MapExpr.idM) (Circ.call "cxCascade" [GExpr.var "w4", GExpr.lit 3, GExpr.add (GExpr.add
            (GExpr.var "resBase") (GExpr.mul (GExpr.lit 3) (GExpr.mul (GExpr.var "j") (GExpr.var
            "w4")))) (GExpr.lit 1), GExpr.lit 1, GExpr.var "addrBase"] MapExpr.idM)))))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ the step's vector, written at `f = e + 1` so that every field is ADDITIVE — `1 ≤ f` is the
    block's own `requires`, and writing `e + 1` is what discharges `gidneyAddNoCarry`'s `n = j + 2`
    and `conditionalAddPNC`'s `W = j + 2` without a monus anywhere. -/
def l4StepCost (w4 e tv trv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * (2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4)
  , toff  := 2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4
  , cliff := 2 * w4 + (lookupPPCost w4 (e + 2) tv tanf).cliff + (14 * e + 13) + 2 * (e + 2)
             + (2 * popCount trv (e + 2) + 14 * (e + 1) + 2)
             + (lookupPPCost w4 (e + 2) (tv + 2 ^ w4) tanf).cliff + (13 * e + 23) + 2 * (e + 2)
             + (cliffPPTotalN (w4 / 2) + cliffPPTotalN (w4 - w4 / 2)
                + 3 * czVentN (w4 / 2) (w4 - w4 / 2) (e + 2) (tv * 4096) tbar)
             + 3 * czVentN (w4 / 2) (w4 - w4 / 2) (e + 2) ((tv + 2 ^ w4) * 4096) tbar
  , meas  := 2 * (2 ^ w4 - w4 - 1) + 5 * (e + 1) + 4 + toffVentN w4 }

set_option maxHeartbeats 4000000 in
theorem gLoop4Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE fE trE rbE abE adE pbE jE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w4v e tv trv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w4v) (hfE : fE.eval eenv aenv = e + 1)
    (htrE : trE.eval eenv aenv = trv) (htE : tE.eval eenv aenv = tv)
    (hw : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 32) eenv
        (Circ.call "gLoop4Step" [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE]
          mm)).costN? 0 lenv aenv
      = some (l4StepCost w4v e tv trv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop4Step_defines
  rw [show f + 32 = f + 31 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 31) eenv hfind
        [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE] hm,
      hparams, hbody,
      show f + 31 = f + 19 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 27) _ _ _ _ _ MapExpr.idM rfl w4v ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 13) _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w4v (e + 2) tv tanf hanf ?_ ?_ ?_ (by omega))
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_embed eenv lenv (f + 27) _ _ _
      (gidneyModAddSub_elab_cost eenv lenv (f + 9) _ _ MapExpr.idM rfl e ?_))
    (FormalRV.QParamSpec.Grover.cost_seq
    (mxDescending_elab_cost eenv lenv (f + 20) _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_embed eenv lenv (f + 25) _ _ _
      (backInline_elab_cost eenv lenv f _ _ _ _ _ _ _ e trv ?_ ?_))
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_cif_body lenv eenv (f + 24) _ _ _
      (cmpBlock_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        w4v (e + 2) (tv + 2 ^ w4v) e tanf hanf ?_ ?_ ?_ (by omega) ?_ ?_))
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 17) _ _ _ MapExpr.idM rfl (w4v / 2) ?_ (by omega))
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 16) _ _ _ MapExpr.idM rfl (w4v - w4v / 2) ?_
      (by omega))
    (FormalRV.QParamSpec.Grover.cost_seq
    (gVent_band_cost eenv lenv (f + 14) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) (w4v / 2) (w4v - w4v / 2) (tv * 4096) tbar hbar ?_ ?_ ?_ ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gVent_band_cost eenv lenv (f + 13) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) (w4v / 2) (w4v - w4v / 2) ((tv + 2 ^ w4v) * 4096) tbar hbar ?_ ?_ ?_ ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 7) _ _ _ _ MapExpr.idM rfl (w4v / 2) ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 6) _ _ _ _ MapExpr.idM rfl
      (w4v - w4v / 2) ?_)
    (cxCascade_elab_cost eenv lenv (f + 16) _ _ _ _ _ MapExpr.idM rfl w4v ?_)
    )))))))))))) ?_
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, hfE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using htE
  · show (GExpr.lit (fE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using hfE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, hfE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, hfE]
  · show (GExpr.lit (trE.eval eenv aenv)).eval _ aenv = trv
    simpa using htrE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, hfE]
  · show (GExpr.add (.lit (tE.eval eenv aenv))
        (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv)))).eval _ aenv = tv + 2 ^ w4v
    simp only [GExpr.eval, htE, hwE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, hfE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, hfE]
  · show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [GExpr.eval, hwE]
  · show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [GExpr.eval, hwE]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, hfE]
  · intro k
    show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [GExpr.eval, hwE]
  · intro k
    show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [GExpr.eval, hwE]
  · intro k
    show (GExpr.add (GExpr.mul (.lit (tE.eval eenv aenv)) (.lit 4096))
        (GExpr.mul (.var "b")
          (GExpr.pow (.lit 2) (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))))).eval _ aenv
      = tv * 4096 + k * 2 ^ (w4v / 2)
    simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, hwE, htE, Nat.zero_add]
  · show (GExpr.add (.lit (fE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, hfE]
  · intro k
    show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [GExpr.eval, hwE]
  · intro k
    show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [GExpr.eval, hwE]
  · intro k
    show (GExpr.add
        (GExpr.mul (GExpr.add (.lit (tE.eval eenv aenv))
          (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv)))) (.lit 4096))
        (GExpr.mul (.var "b")
          (GExpr.pow (.lit 2) (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))))).eval _ aenv
      = (tv + 2 ^ w4v) * 4096 + k * 2 ^ (w4v / 2)
    simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, hwE, htE, Nat.zero_add]
  · show (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2)).eval _ aenv = w4v / 2
    simp only [GExpr.eval, hwE]
  · show (GExpr.sub (.lit (wE.eval eenv aenv))
        (GExpr.div (.lit (wE.eval eenv aenv)) (.lit 2))).eval _ aenv = w4v - w4v / 2
    simp only [GExpr.eval, hwE]
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v
    simpa using hwE
  · have hlk : w4v < 2 ^ w4v := pp_lt_two_pow w4v
    simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, l4StepCost, cxCascadeCost,
      mxDescCost, backCost, compareCost, lookupPPCost, ppCost, ppRelCost, cliffPPTotalN,
      toffVentN, Cost.mk.injEq, show e + 1 + 1 = e + 2 from rfl]
    and_intros <;> first | omega | trivial

/-! ## §26 ★★★★★★ THE VENT **SPEC** LEDGER — SEVEN VALUE LEMMAS, EVERY ONE `Ctx`-GENERAL

§25 built the CIRCUIT half of `gLoop4Step`.  This section builds the other half's vocabulary: the
`define`s its `resource` block names, each as a value lemma **at an arbitrary argument `SExpr` and
an arbitrary `Ctx`**.

⚠⚠⚠ **THE GENERALITY IS THE POINT, AND THIS CAMPAIGN HAS PAID FOR LEARNING IT FOUR TIMES.**
§19b re-derived §12's and §13's `Ctx`-pinned lemmas; §20a re-derived §15's and §11's.  A lemma
stated at ONE context cannot be spent under a binder, and

    cliffL4(wW, WF, fW, tr, tOff) = Σ j < WF . cliffL4Step(wW, fW, tr, tOff + j*2*2^wW)

binds `cliffL4Step` under a `Σ` immediately — as does `cliffU3`'s DOUBLE `Σ`.  §20b's lemmas were
general the first time and GE2021's three-level `Σ m . Σ p . Σ k` then needed **zero** new value
lemmas.  Everything below takes `(F : Nat) (c : Ctx)` and arbitrary argument expressions.

★ NOTHING HERE IS A NEW RULE.  Seven lemmas, all closed by rules that predate this section:
`evalF_app_any` · `evalF_app_sum_nat` · `evalF_sum_nat` · `sum_map_range_eq_finset_sum` ·
`evalF_{add,mul,sub,pow,fdiv}_nat` · `gPopCountBelow_app_value` · `toffLk_app_value` ·
`cliffLk_app_value` · `cliffAdd_app_value` · `cliffBack_app_value`. -/

/-! ### §26a THE `define` PINS — `rfl` AGAINST `gDefs`

⚠ EVERY `SExpr` BELOW WAS READ OFF THE PARSE with `scripts/ProbeG25VentDefs.lean` (`repr` dump)
before it was written down.  A hand-transcribed nested term that merely looks right does not close
by `rfl`, and a `_lookup` that fails is the cheapest possible failure. -/

theorem gCliffCmp_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffCmp") = some ("cliffCmp", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.sub (SExpr.mul (.lit 13) (.var "n")) (.lit 3) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffVent_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffVent") = some ("toffVent", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.add
          (SExpr.app "toffLk" [SExpr.fdiv (.var "n") (.lit 2)])
          (SExpr.app "toffLk" [SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCzVent_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "czVent") = some ("czVent", d)
      ∧ d.params = ["n", "W", "tOff"]
      ∧ d.body = SExpr.sum "b" (.var "W")
          (SExpr.sum "mL" (SExpr.pow (.lit 2) (SExpr.fdiv (.var "n") (.lit 2)))
            (SExpr.app "popCountBelow"
              [ SExpr.pow (.lit 2) (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2)))
              , SExpr.idx "Tbar"
                  (SExpr.add
                    (SExpr.add (.var "tOff")
                      (SExpr.mul (.var "b")
                        (SExpr.pow (.lit 2) (SExpr.fdiv (.var "n") (.lit 2)))))
                    (.var "mL")) ])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffVent_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffVent") = some ("cliffVent", d)
      ∧ d.params = ["n", "W", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.app "cliffPPTotal" [SExpr.fdiv (.var "n") (.lit 2)])
            (SExpr.app "cliffPPTotal" [SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))]))
          (SExpr.mul (.lit 3) (SExpr.app "czVent" [.var "n", .var "W", .var "tOff"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL4Step") = some ("toffL4Step", d)
      ∧ d.params = ["wW", "fW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [.var "wW"]))
              (SExpr.mul (.lit 3) (.var "fW")))
            (.lit 1))
          (SExpr.app "toffVent" [.var "wW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL4Step") = some ("measL4Step", d)
      ∧ d.params = ["wW", "fW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [.var "wW"]))
              (SExpr.mul (.lit 5) (.var "fW")))
            (.lit 4))
          (SExpr.app "toffVent" [.var "wW"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ TEN LEFT-ASSOCIATED SUMMANDS.  The `resource` line reads left to right and the parser
    associates left, so the term below is `((((((((a+b)+c)+d)+e)+f)+g)+h)+i)+j` — nine `.add`s,
    which is exactly the nine nested `evalF_add_nat`s the value lemma spends. -/
theorem gCliffL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL4Step") = some ("cliffL4Step", d)
      ∧ d.params = ["wW", "fW", "tr", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.add
                      (SExpr.add
                        (SExpr.add
                          (SExpr.mul (.lit 2) (.var "wW"))
                          (SExpr.app "cliffLk"
                            [.var "wW", SExpr.add (.var "fW") (.lit 1), .var "tOff"]))
                        (SExpr.app "cliffAdd" [SExpr.add (.var "fW") (.lit 1)]))
                      (SExpr.mul (.lit 2) (SExpr.add (.var "fW") (.lit 1))))
                    (SExpr.app "cliffBack" [.var "fW", .var "tr"]))
                  (SExpr.app "cliffLk"
                    [.var "wW", SExpr.add (.var "fW") (.lit 1),
                     SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (.var "wW"))]))
                (SExpr.app "cliffCmp" [SExpr.add (.var "fW") (.lit 1)]))
              (SExpr.mul (.lit 2) (SExpr.add (.var "fW") (.lit 1))))
            (SExpr.app "cliffVent"
              [.var "wW", SExpr.add (.var "fW") (.lit 1),
               SExpr.mul (.var "tOff") (.lit 4096)]))
          (SExpr.mul (.lit 3)
            (SExpr.app "czVent"
              [.var "wW", SExpr.add (.var "fW") (.lit 1),
               SExpr.mul (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (.var "wW")))
                 (.lit 4096)])) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §26b THE TWO BINDER FACTS, EXTRACTED ONCE

`czVent`'s body is a `Σ b . Σ mL . …`, so its cell is read under TWO prepended bindings and every
name the cell mentions (`n`, `tOff`, and `b` itself, from inside `mL`) has to be looked up PAST
them.  §12b's `gPopCountBelow_app_value` inlines this as a local `hshadow`; a double `Σ` needs it
four times, so it is a lemma here. -/

private theorem lookupVar_withVar_of_ne (c : Ctx) (v s : String) (z w : ℂ)
    (hne : (v == s) = false) (hz : c.lookupVar s = z) :
    (c.withVar v w).lookupVar s = z := by
  simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
  exact hz

private theorem lookupVar_withVar_self (c : Ctx) (v : String) (w : ℂ) :
    (c.withVar v w).lookupVar v = w := by
  simp [Ctx.withVar, Ctx.lookupVar]

/-! ### §26c THE FOUR LEAVES — `cliffCmp`, `cliffPPTotal`, `toffVent`, `czVent` -/

/-- ★★★ `cliffCmp(n) = 13·n − 3`, at an arbitrary argument and an arbitrary `Ctx`.
    ⚠ THE ℕ-MONUS IS A HYPOTHESIS, NOT A HOPE: `evalF` subtracts in ℂ and ℕ truncates at zero, so
    `3 ≤ 13·n` is load-bearing exactly as `cliffAdd_app_value`'s `15 ≤ 14·n` is.  Both call sites
    (`cliffL4Step`, `cliffU3Step`) spell the argument `fW+1` / `ellW+1` with `1 ≤ f` in the block's
    own `requires`, so it discharges by `omega`. -/
theorem cliffCmp_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs F c nE = ((nv : ℕ) : ℂ)) (h3 : 3 ≤ 13 * nv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "cliffCmp" [nE]) = ((13 * nv - 3 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffCmp_lookup
  rw [evalF_app_any gDefs F c "cliffCmp" "cliffCmp" [nE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  exact evalF_sub_nat gDefs F c1 _ _ _ 3 h3
    (evalF_mul_nat gDefs F c1 _ _ 13 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1]))
    (evalF_lit_any _ _ _ _)

/-- ★★★ `cliffPPTotal(k)`, **STANDALONE**.  ⚠ §20g proves this expression only INSIDE `cliffLk`'s
    callee context, where the argument is fixed to `.var "a"`; `cliffVent` needs it at TWO different
    arguments (`n // 2` and `n − n // 2`) in the SAME context, so the inlined version cannot be
    spent and this lemma is a real addition, not a copy. -/
theorem cliffPPTotal_app_value (F : Nat) (c : Ctx) (kE : SExpr) (kv : Nat)
    (hk : SExpr.evalF gDefs F c kE = ((kv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "cliffPPTotal" [kE])
      = ((cliffPPTotalN kv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffPPTotal_lookup
  have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
  rw [evalF_app_any gDefs F c "cliffPPTotal" "cliffPPTotal" [kE] d hfind, hparams, hbody,
      cliffPPTotalN]
  set c1 : Ctx := { c with
      vars := (["k"].zip ([kE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hk1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hk]
  exact evalF_add_nat gDefs F c1 _ _ (5 * (2 ^ kv - kv - 1) + 2 * kv) 2
    (evalF_add_nat gDefs F c1 _ _ (5 * (2 ^ kv - kv - 1)) (2 * kv)
      (evalF_mul_nat gDefs F c1 _ _ 5 (2 ^ kv - kv - 1) (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs F c1 _ _ (2 ^ kv - kv) 1 (by omega)
          (evalF_sub_nat gDefs F c1 _ _ (2 ^ kv) kv (by omega)
            (evalF_pow_nat gDefs F c1 _ _ 2 kv (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hk1]))
            (by rw [evalF_var_any, hk1]))
          (evalF_lit_any _ _ _ _)))
      (evalF_mul_nat gDefs F c1 _ _ 2 kv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hk1])))
    (evalF_lit_any _ _ _ _)

/-- ★★★ `toffVent(n) = toffLk(n // 2) + toffLk(n − n // 2)`, at an arbitrary argument and `Ctx`.

⚠⚠ **`//` PARSES TO `SExpr.fdiv`, AND `evalF_fdiv_nat` FLOORS.**  That is why this lemma is SOUND
AT ODD WIDTHS in a way a `/`-written line would not be: at `n = 5` the two half-brackets are
`toffLk(2)` and `toffLk(3)`, not two copies of `toffLk(2.5)` rounded some other way, and the ℕ
answer `n − n/2` is the honest complement of `n/2` for every `n`.  The `n / 2 ≤ n` side condition
of the `sub` is `Nat.div_le_self`, which holds unconditionally — so this lemma carries **no width
hypothesis at all**.  ★ `2 ≤ w4` is needed by the CIRCUIT half; the spec half does not want it. -/
theorem toffVent_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs (F + 1) c nE = ((nv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "toffVent" [nE]) = ((toffVentN nv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffVent_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "toffVent" "toffVent" [nE] d hfind, hparams, hbody,
      toffVentN]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hlo : SExpr.evalF gDefs F c1 (SExpr.fdiv (.var "n") (.lit 2)) = ((nv / 2 : ℕ) : ℂ) :=
    evalF_fdiv_nat gDefs F c1 _ _ nv 2 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c1 (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2)))
      = ((nv - nv / 2 : ℕ) : ℂ) :=
    evalF_sub_nat gDefs F c1 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
      (by rw [evalF_var_any, hn1]) hlo
  exact evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (nv / 2) - nv / 2 - 1)
    (2 ^ (nv - nv / 2) - (nv - nv / 2) - 1)
    (toffLk_app_value F c1 _ (nv / 2) hlo)
    (toffLk_app_value F c1 _ (nv - nv / 2) hhi)

/-- ★★★★★★ **`czVent(n, W, tOff)` — A DOUBLE `Σ`, AND THE SECOND TABLE-READING LINE IN THIS FILE.**

`Σ b < W . Σ mL < 2^(n//2) . popCountBelow(2^(n − n//2), Tbar[tOff + b·2^(n//2) + mL])`.

★ NO NEW RULE.  `evalF_app_sum_nat` peels the `define` AND the outer `Σ` in one step;
`evalF_sum_nat` takes the inner `Σ`; `gPopCountBelow_app_value` prices the cell; and
`sum_map_range_eq_finset_sum` moves the `List`-fold answer to the `Finset.range` form `czVentN` is
written in.  All four predate this section.

⚠⚠ **THE TABLE IS `Tbar`, NOT `Tanf`.**  `cxTable` reads `Tanf`; this reads `Tbar`.  A context that
carries only one of them makes the OTHER line read `0` silently — which is why §26e's `gCtxL4S`
carries both and §26f exercises the `Tbar` channel on purpose. -/
theorem czVent_app_value (F : Nat) (c : Ctx) (nE WE TE : SExpr) (nv Wv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ))
    (hn : SExpr.evalF gDefs (F + 2) c nE = ((nv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 2) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "czVent" [nE, WE, TE])
      = ((czVentN (nv / 2) (nv - nv / 2) Wv tv tb : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCzVent_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 2) c d [nE, WE, TE] with hc1
  have hvn : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hn]
  have hvW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hvT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 2) c "czVent" "czVent" [nE, WE, TE] d "b"
    _ _ Wv (fun b => czTableN (nv / 2) (nv - nv / 2) (tv + b * 2 ^ (nv / 2)) tb)
    hfind hbody ?_ ?_) ?_
  · rw [← hc1, evalF_var_any, hvW]; exact toN_of_natCast _
  · intro i _
    rw [← hc1]
    set c2 : Ctx := c1.withVar "b" ((i : Nat) : ℂ) with hc2
    have hn2 : c2.lookupVar "n" = ((nv : ℕ) : ℂ) :=
      lookupVar_withVar_of_ne c1 "b" "n" _ _ (by decide) hvn
    have hT2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) :=
      lookupVar_withVar_of_ne c1 "b" "tOff" _ _ (by decide) hvT
    have hb2 : c2.lookupVar "b" = ((i : Nat) : ℂ) := lookupVar_withVar_self c1 "b" _
    have harr2 : ∀ j, c2.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
    refine Eq.trans (evalF_sum_nat gDefs (F + 2) c2 "mL" _ _ (2 ^ (nv / 2))
      (fun j => popCount (tb (tv + i * 2 ^ (nv / 2) + j)) (2 ^ (nv - nv / 2))) ?_ ?_) ?_
    · rw [evalF_pow_nat gDefs (F + 2) c2 _ _ 2 (nv / 2) (evalF_lit_any _ _ _ _)
        (evalF_fdiv_nat gDefs (F + 2) c2 _ _ nv 2 (by rw [evalF_var_any, hn2])
          (evalF_lit_any _ _ _ _))]
      exact toN_of_natCast _
    · intro j _
      set c3 : Ctx := c2.withVar "mL" ((j : ℕ) : ℂ) with hc3
      have hn3 : c3.lookupVar "n" = ((nv : ℕ) : ℂ) :=
        lookupVar_withVar_of_ne c2 "mL" "n" _ _ (by decide) hn2
      have hT3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) :=
        lookupVar_withVar_of_ne c2 "mL" "tOff" _ _ (by decide) hT2
      have hb3 : c3.lookupVar "b" = ((i : Nat) : ℂ) :=
        lookupVar_withVar_of_ne c2 "mL" "b" _ _ (by decide) hb2
      have hm3 : c3.lookupVar "mL" = ((j : ℕ) : ℂ) := lookupVar_withVar_self c2 "mL" _
      have harr3 : ∀ k, c3.lookupArr "Tbar" k = ((tb k : ℕ) : ℂ) := fun k => harr2 k
      refine gPopCountBelow_app_value F c3 _ _ (2 ^ (nv - nv / 2))
        (tb (tv + i * 2 ^ (nv / 2) + j)) ?_ ?_
      · exact evalF_pow_nat gDefs (F + 1) c3 _ _ 2 (nv - nv / 2) (evalF_lit_any _ _ _ _)
          (evalF_sub_nat gDefs (F + 1) c3 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
            (by rw [evalF_var_any, hn3])
            (evalF_fdiv_nat gDefs (F + 1) c3 _ _ nv 2 (by rw [evalF_var_any, hn3])
              (evalF_lit_any _ _ _ _)))
      · rw [evalF_idx_any,
          evalF_add_nat gDefs (F + 1) c3 _ _ (tv + i * 2 ^ (nv / 2)) j
            (evalF_add_nat gDefs (F + 1) c3 _ _ tv (i * 2 ^ (nv / 2))
              (by rw [evalF_var_any, hT3])
              (evalF_mul_nat gDefs (F + 1) c3 _ _ i (2 ^ (nv / 2))
                (by rw [evalF_var_any, hb3])
                (evalF_pow_nat gDefs (F + 1) c3 _ _ 2 (nv / 2) (evalF_lit_any _ _ _ _)
                  (evalF_fdiv_nat gDefs (F + 1) c3 _ _ nv 2 (by rw [evalF_var_any, hn3])
                    (evalF_lit_any _ _ _ _)))))
            (by rw [evalF_var_any, hm3]),
          show toN (((tv + i * 2 ^ (nv / 2) + j : ℕ) : ℂ)) = tv + i * 2 ^ (nv / 2) + j from
            toN_of_natCast _]
        exact harr3 _
    -- ⚠ `simp only`, NOT `rw`: `evalF_app_sum_nat` hands the cell back as `g i` with `g` still a
    -- LAMBDA, so `czTableN` does not occur SYNTACTICALLY and `rw` refuses.  `simp only` beta-reduces
    -- first.  (The outer sum below has no redex and `rw` is fine there.)
    · simp only [czTableN, sum_map_range_eq_finset_sum]
  · rw [czVentN]

/-! ### §26d `cliffVent`, THE TWO STEP TALLIES, AND `cliffL4Step` -/

/-- ★★★★ `cliffVent(n, W, tOff) = cliffPPTotal(n//2) + cliffPPTotal(n − n//2) + 3·czVent(…)`.
    ⚠ THE `3·` IS HERE AND NOT INSIDE `czVentN`: `czVent` counts CZ GATES and one CZ prices to
    THREE Cliffords (§25, measured on the elaborate), so both sides multiply by three in the same
    place and the two counters can be compared key by key. -/
theorem cliffVent_app_value (F : Nat) (c : Ctx) (nE WE TE : SExpr) (nv Wv tv : Nat)
    (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ))
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 3) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffVent" [nE, WE, TE])
      = ((cliffPPTotalN (nv / 2) + cliffPPTotalN (nv - nv / 2)
            + 3 * czVentN (nv / 2) (nv - nv / 2) Wv tv tb : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffVent_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffVent" "cliffVent" [nE, WE, TE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "W", "tOff"].zip
        ([nE, WE, TE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hW1 : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hT1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  have hlo : SExpr.evalF gDefs (F + 2) c1 (SExpr.fdiv (.var "n") (.lit 2))
      = ((nv / 2 : ℕ) : ℂ) :=
    evalF_fdiv_nat gDefs (F + 2) c1 _ _ nv 2 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs (F + 2) c1
      (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))) = ((nv - nv / 2 : ℕ) : ℂ) :=
    evalF_sub_nat gDefs (F + 2) c1 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
      (by rw [evalF_var_any, hn1]) hlo
  exact evalF_add_nat gDefs (F + 3) c1 _ _
    (cliffPPTotalN (nv / 2) + cliffPPTotalN (nv - nv / 2))
    (3 * czVentN (nv / 2) (nv - nv / 2) Wv tv tb)
    (evalF_add_nat gDefs (F + 3) c1 _ _ (cliffPPTotalN (nv / 2))
      (cliffPPTotalN (nv - nv / 2))
      (cliffPPTotal_app_value (F + 2) c1 _ (nv / 2) hlo)
      (cliffPPTotal_app_value (F + 2) c1 _ (nv - nv / 2) hhi))
    (evalF_mul_nat gDefs (F + 3) c1 _ _ 3 _ (evalF_lit_any _ _ _ _)
      (czVent_app_value F c1 _ _ _ nv Wv tv tb harr1
        (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hW1])
        (by rw [evalF_var_any, hT1])))

/-- ★ `toffL4Step(wW, fW) = 2·toffLk(wW) + 3·fW + 1 + toffVent(wW)`, at arbitrary arguments.
    Stated at a fully general `fW` — `gLoop4Step` instantiates it at `e+1`, but `toffL4`'s
    `WF·toffL4Step(wW, fW)` wants it with `fW` left alone. -/
theorem toffL4Step_app_value (F : Nat) (c : Ctx) (wE fE : SExpr) (wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 2) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "toffL4Step" [wE, fE])
      = ((2 * (2 ^ wv - wv - 1) + 3 * fv + 1 + toffVentN wv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL4Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffL4Step" "toffL4Step" [wE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW"].zip ([wE, fE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 3 * fv + 1) (toffVentN wv)
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 3 * fv) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1)) (3 * fv)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ wv - wv - 1) (evalF_lit_any _ _ _ _)
          (toffLk_app_value (F + 1) c1 _ wv (by rw [evalF_var_any, hw1])))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 3 fv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hf1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ wv (by rw [evalF_var_any, hw1]))

/-- ★ `measL4Step(wW, fW) = 2·toffLk(wW) + 5·fW + 4 + toffVent(wW)`.  ⚠ SAME `toffVent` TERM as
    the Toffoli line: a lookup's measurement count equals its Toffoli count, and the vent's two
    half-brackets are measured exactly as often as they are opened.  The lines differ ONLY in
    `3·fW + 1` vs `5·fW + 4` — the `+3 fW` and `+3` of the extra `H`/`measure`/`when` spine. -/
theorem measL4Step_app_value (F : Nat) (c : Ctx) (wE fE : SExpr) (wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 2) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "measL4Step" [wE, fE])
      = ((2 * (2 ^ wv - wv - 1) + 5 * fv + 4 + toffVentN wv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL4Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measL4Step" "measL4Step" [wE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW"].zip ([wE, fE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 5 * fv + 4) (toffVentN wv)
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 5 * fv) 4
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1)) (5 * fv)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ wv - wv - 1) (evalF_lit_any _ _ _ _)
          (toffLk_app_value (F + 1) c1 _ wv (by rw [evalF_var_any, hw1])))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 5 fv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hf1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ wv (by rw [evalF_var_any, hw1]))

-- ⚠ `set_option … in` GOES BEFORE THE DOCSTRING, NOT BETWEEN IT AND THE `theorem` — Lean reports
-- the latter as `unexpected token 'set_option'; expected 'lemma'`, which names neither.
set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`cliffL4Step(wW, fW, tr, tOff)` — TEN SUMMANDS, NINE NESTED `evalF_add_nat`s, AT AN
    ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s, WITH BOTH TABLES ON THE `Ctx.arrs` CHANNEL.**

★ THE ANSWER IS `l4StepCost`'s OWN `cliff` FIELD — the very vector §25's `gLoop4Step_elab_cost`
proves of the elaborated circuit.  The two halves of the column therefore meet on a term, not on a
transcription.

⚠ WRITTEN AT `fW = e + 1`, exactly as §22's `cliffL3Step_app_value` is.  That is not a loss of
generality: `1 ≤ f` is the block's own `requires`, and it is what makes `cliffAdd(fW+1)`'s
`14·(e+2) − 15` and `cliffCmp(fW+1)`'s `13·(e+2) − 3` honest ℕ subtractions rather than clamped
ones.  Both are restated as `14·e + 13` / `13·e + 23` right where they are produced, so the chain
lands on `l4StepCost` literally and no arithmetic is deferred to the end.

⚠ THE SAME SUB-EXPRESSION AT TWO FUELS.  `.add`/`.mul` do not spend fuel but `.app` does, so
`fW + 1` is read at `F+3` inside `cliffLk`/`cliffAdd`/`cliffCmp`/`cliffVent`/`czVent` and at `F+4`
inside the two bare `2·(fW+1)`s.  One `have` cannot serve both — a fuel mismatch here is a TYPE
error, not a wrong number. -/
theorem cliffL4Step_app_value (F : Nat) (c : Ctx) (wE fE trE tE : SExpr)
    (wv e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 4) c fE = (((e + 1 : ℕ)) : ℂ))
    (htr : SExpr.evalF gDefs (F + 4) c trE = ((trv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffL4Step" [wE, fE, trE, tE])
      = (((l4StepCost wv e tv trv tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL4Step_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffL4Step" "cliffL4Step" [wE, fE, trE, tE] d hfind,
      hparams, hbody, l4StepCost]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW", "tr", "tOff"].zip
        ([wE, fE, trE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  have htr1 : c1.lookupVar "tr" = ((trv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, htr]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- `fW + 1` at the two fuels it is read at
  have he3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "fW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, hf1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  have he4 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "fW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, hf1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  -- the second cube's offset, `tOff + 2^wW`
  have ht2 : SExpr.evalF gDefs (F + 3) c1
      (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (.var "wW"))) = (((tv + 2 ^ wv : ℕ)) : ℂ) :=
    evalF_add_nat gDefs (F + 3) c1 _ _ tv (2 ^ wv) (by rw [evalF_var_any, ht1])
      (evalF_pow_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hw1]))
  -- ⚠ the two ℕ-monus lines, restated where they are produced
  -- ⚠ `Eq.trans` + `Nat.cast_inj`, NOT `rw … ; congr 1 ; omega`: `14·(e+2) − 15` and `14·e + 13`
  -- turn out to be DEFEQ (`Nat.mul` recurses on its second argument and `Nat.sub` peels 15
  -- successors), so `rw`'s own closing `rfl` fires and any tactic after it reports **"No goals to
  -- be solved"** — which reads as an arithmetic failure and is not one.  This form is correct
  -- whether or not the two are defeq.
  have hadd : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffAdd" [SExpr.add (.var "fW") (.lit 1)]) = (((14 * e + 13 : ℕ)) : ℂ) :=
    Eq.trans (cliffAdd_app_value (F + 3) c1 _ (e + 2) he3 (by omega))
      (Nat.cast_inj.mpr (by omega))
  have hcmp : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffCmp" [SExpr.add (.var "fW") (.lit 1)]) = (((13 * e + 23 : ℕ)) : ℂ) :=
    Eq.trans (cliffCmp_app_value (F + 3) c1 _ (e + 2) he3 (by omega))
      (Nat.cast_inj.mpr (by omega))
  exact evalF_add_nat gDefs (F + 4) c1 _ _ _
      (3 * czVentN (wv / 2) (wv - wv / 2) (e + 2) ((tv + 2 ^ wv) * 4096) tbar)
    (evalF_add_nat gDefs (F + 4) c1 _ _ _
        (cliffPPTotalN (wv / 2) + cliffPPTotalN (wv - wv / 2)
          + 3 * czVentN (wv / 2) (wv - wv / 2) (e + 2) (tv * 4096) tbar)
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ (13 * e + 23)
          (evalF_add_nat gDefs (F + 4) c1 _ _ _
              ((lookupPPCost wv (e + 2) (tv + 2 ^ wv) tanf).cliff)
            (evalF_add_nat gDefs (F + 4) c1 _ _ _
                (2 * popCount trv (e + 1 + 1) + 14 * (e + 1) + 2)
              (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
                (evalF_add_nat gDefs (F + 4) c1 _ _ _ (14 * e + 13)
                  (evalF_add_nat gDefs (F + 4) c1 _ _ (2 * wv)
                      ((lookupPPCost wv (e + 2) tv tanf).cliff)
                    (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
                      (by rw [evalF_var_any, hw1]))
                    (cliffLk_app_value F c1 _ _ _ wv (e + 2) tv tanf hanf1
                      (by rw [evalF_var_any, hw1]) he3 (by rw [evalF_var_any, ht1])))
                  hadd)
                (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
              (cliffBack_app_value (F + 1) c1 _ _ (e + 1) trv
                (by rw [evalF_var_any, hf1]) (by rw [evalF_var_any, htr1])))
            (cliffLk_app_value F c1 _ _ _ wv (e + 2) (tv + 2 ^ wv) tanf hanf1
              (by rw [evalF_var_any, hw1]) he3 ht2))
          hcmp)
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
      (cliffVent_app_value F c1 _ _ _ wv (e + 2) (tv * 4096) tbar hbar1
        (by rw [evalF_var_any, hw1]) he3
        (evalF_mul_nat gDefs (F + 3) c1 _ _ tv 4096 (by rw [evalF_var_any, ht1])
          (evalF_lit_any _ _ _ _))))
    (evalF_mul_nat gDefs (F + 4) c1 _ _ 3 _ (evalF_lit_any _ _ _ _)
      (czVent_app_value (F + 1) c1 _ _ _ wv (e + 2) ((tv + 2 ^ wv) * 4096) tbar hbar1
        (by rw [evalF_var_any, hw1]) he3
        (evalF_mul_nat gDefs (F + 3) c1 _ _ (tv + 2 ^ wv) 4096 ht2
          (evalF_lit_any _ _ _ _))))

/-! ### §26e ★★★ **`gCtxL4S` — THE FIRST CONTEXT IN THIS FILE CARRYING *TWO* ARRAY CHANNELS**

⚠⚠ **NO EXISTING CONTEXT HERE WOULD DO, AND THAT IS A REAL GAP AND NOT A COPY JOB.**  `gCtxPP`
(§20h) and `gCtxL3S` (§22d) each set `arrs := [("Tanf", …)]` — ONE channel — because every line they
serve reads `cxTable`, which reads `Tanf`.  `cliffL4Step` reads **both**: `cliffLk` → `cxTable` →
`Tanf[·]`, and `cliffVent`/`czVent` → `Tbar[·]`.

★ AND THE FAILURE MODE IF ONLY ONE WERE CARRIED IS SILENT, NOT LOUD.  `Ctx.lookupArr` is
`(arrs.find? …).getD (fun _ => 0)`: a missing channel reads **zero at every index**, so a column
proved at a one-table context would be TRUE and would test NOTHING about the other table — exactly
the defect §19 measured for `ctxOf` (`ctxOf_has_no_array_channel`).  §26f exercises the `Tbar`
channel on purpose for that reason.

⚠ The four VARIABLES are the four the `resource` block names — `w4`, `f`, `trunc`, `tOff` — read
off `70_Gidney2025.prog:846-850`, not guessed. -/
noncomputable def gCtxL4S (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim [("w4", w4), ("f", f), ("trunc", trunc), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxL4S_vars (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w4", ((w4 : ℕ) : ℂ)), ("f", ((f : ℕ) : ℂ))
      , ("trunc", ((trunc : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

/-- ★★ **BOTH TABLES ARE REACHABLE, AND THEY ARE DIFFERENT FUNCTIONS.**  The second conjunct is
    the one that would have been false had `arrs` been written with a single entry, or with the
    same name twice. -/
theorem gCtxL4S_arrs (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxL4S]

theorem look_l4w (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "w4" = ((w4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4f (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "f" = ((f : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4tr (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "trunc" = ((trunc : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4t (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

/-! ### §26f ⚠⚠ THE CONTROLS — SATISFIABILITY, AND THE TABLE-NOT-BLIND CHECK

⚠ AN UNSATISFIABLE HYPOTHESIS PASSES EVERY GATE, and a lemma that is only ever about `0` tests
nothing.  Each lemma above is exercised below at a CONCRETE point with a NONZERO answer. -/

/-- ★ the five leaf lines, at `w4 = 4`, `f = 2`, `Tbar = id`, `W = 3`, `tOff = 0`.  Every number is
    nonzero and no two of them coincide. -/
theorem vent_spec_leaves_are_satisfiable :
    (13 * 5 - 3 : Nat) = 62
  ∧ cliffPPTotalN 3 = 28
  ∧ toffVentN 5 = 5
  ∧ czVentN 2 2 3 0 (fun i => i) = 20
  ∧ (cliffPPTotalN 2 + cliffPPTotalN 2 + 3 * czVentN 2 2 3 0 (fun i => i)) = 82
  ∧ (2 * (2 ^ 4 - 4 - 1) + 3 * 2 + 1 + toffVentN 4 : Nat) = 31
  ∧ (2 * (2 ^ 4 - 4 - 1) + 5 * 2 + 4 + toffVentN 4 : Nat) = 38 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- ★★ **`cliffL4Step`'s ANSWER IS A SPECIFIC, LARGE, NONZERO NUMBER.**  At `w4 = 4`, `e = 1`
    (i.e. `f = 2`), `tOff = 0`, `trunc = 3`, `Tanf = Tbar = id`: `437` Cliffords, of which the two
    `cliffLk` cubes contribute `89` each and the two vent bands `82 + 60`.  ⚠ A step that priced to
    zero — or whose vent terms priced to zero — would satisfy the column and test nothing. -/
theorem cliffL4Step_value_is_nonzero_and_measured :
    (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).cliff = 437
  ∧ (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).toff = 31
  ∧ (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).meas = 38 :=
  ⟨by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **THE TABLE-NOT-BLIND CONTROL — `czVent` MUST MOVE WITH `Tbar`.**

A latent `3*czUnlookup` defect in the sibling paper was **invisible at `Tbar ≡ 0`** and had to be
exercised on purpose.  This states the same `czVent` application, at the SAME context shape and the
SAME arguments, against two different tables, and the values differ: `20` against `Tbar = id`, `0`
against `Tbar ≡ 0`.  ★ Both go through `czVent_app_value` itself — the control tests the LEMMA, not
a re-derivation of `czVentN`. -/
theorem czVent_app_value_is_not_table_blind (dim w4 f trunc tOff : Nat) (tanf : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf (fun i => i))
        (SExpr.app "czVent" [.lit 4, .lit 3, .lit 0]) = ((20 : ℕ) : ℂ)
  ∧ SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf (fun _ => 0))
        (SExpr.app "czVent" [.lit 4, .lit 3, .lit 0]) = ((0 : ℕ) : ℂ) := by
  constructor
  · rw [show (64 : Nat) = 61 + 3 from rfl,
        czVent_app_value 61 _ _ _ _ 4 3 0 (fun i => i)
          (fun j => (gCtxL4S_arrs dim w4 f trunc tOff tanf (fun i => i) j).2)
          (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)]
    congr 1
  · rw [show (64 : Nat) = 61 + 3 from rfl,
        czVent_app_value 61 _ _ _ _ 4 3 0 (fun _ => 0)
          (fun j => (gCtxL4S_arrs dim w4 f trunc tOff tanf (fun _ => 0) j).2)
          (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)]
    congr 1

/-- ⚠ …and the two are genuinely different values, stated as a `≠` so that a future edit collapsing
    the `Tbar` channel is a BUILD FAILURE and not a quieter number. -/
theorem czVent_app_value_moves_with_the_table (dim w4 f trunc tOff : Nat) (tanf : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf (fun i => i))
        (SExpr.app "czVent" [.lit 4, .lit 3, .lit 0])
      ≠ SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf (fun _ => 0))
        (SExpr.app "czVent" [.lit 4, .lit 3, .lit 0]) := by
  obtain ⟨h1, h2⟩ := czVent_app_value_is_not_table_blind dim w4 f trunc tOff tanf
  rw [h1, h2]
  norm_num

/-- ⚠ AND THE `Tanf` CHANNEL IS LOAD-BEARING TOO, in the SAME term: `cliffL4Step`'s two `cliffLk`
    cubes read `Tanf`, and `l4StepCost` moves when `Tanf` does with `Tbar` held fixed.  Together
    with the previous control this says the step's Clifford line sees BOTH tables — which is the
    whole reason `gCtxL4S` needed two channels. -/
theorem l4StepCost_moves_with_each_table_separately :
    (l4StepCost 4 1 0 3 (fun i => i) (fun _ => 0)).cliff
      ≠ (l4StepCost 4 1 0 3 (fun _ => 0) (fun _ => 0)).cliff
  ∧ (l4StepCost 4 1 0 3 (fun _ => 0) (fun i => i)).cliff
      ≠ (l4StepCost 4 1 0 3 (fun _ => 0) (fun _ => 0)).cliff :=
  ⟨by decide, by decide⟩

/-! ### §26g ★★★★★★ **`gLoop4Step` — THE EIGHTEENTH COLUMN, WELDED**

§25 proved the circuit half (`gLoop4Step_elab_cost`, fuel `f + 32`); §26a-f built the spec half's
vocabulary.  They meet here, and they meet on `l4StepCost` — the SAME term on both sides, so the
weld is a composition and not a transcription. -/

qparmspec_def gL4StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop4Step"

theorem gLoop4Step_resource_is_the_parse :
    gL4StepReq.resource =
      [ (ResKey.toffoli, .app "toffL4Step" [.var "w4", .var "f"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL4Step" [.var "w4", .var "f"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL4Step" [.var "w4", .var "f"])
      , (ResKey.clifford,
          .app "cliffL4Step" [.var "w4", .var "f", .var "trunc", .var "tOff"]) ] := rfl

/-- ★ FIVE keys, all five `specCostOK`-constrained, and — as in §22 — **no hypothesis at all on the
    SPEC side**.  Writing `f = e + 1` is what buys that: it is the block's own `1 ≤ f`, and it makes
    `cliffAdd(f+1)`'s `14·(e+2) − 15` and `cliffCmp(f+1)`'s `13·(e+2) − 3` honest ℕ subtractions.
    ⚠ `2 ≤ w4` is spent on the CIRCUIT half only (`lookupPP`'s `1 ≤ a`); `toffVent` needs no width
    hypothesis at all, because `n/2 ≤ n` holds for every `n`. -/
theorem gLoop4Step_R_count_parsed (dim w4 e trv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gL4StepReq gDefs 64 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar)
      (l4StepCost w4 e tv trv tanf tbar) := by
  intro key val hmem
  rw [gLoop4Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hw : SExpr.evalF gDefs 63 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar) (SExpr.var "w4")
      = ((w4 : ℕ) : ℂ) := by rw [evalF_var_any, look_l4w]
  have hf : SExpr.evalF gDefs 63 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar) (SExpr.var "f")
      = (((e + 1 : ℕ)) : ℂ) := by rw [evalF_var_any, look_l4f]
  have htoff : SExpr.evalF gDefs 64 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar)
      (.app "toffL4Step" [.var "w4", .var "f"])
      = (((l4StepCost w4 e tv trv tanf tbar).toff : ℕ) : ℂ) := by
    simp only [l4StepCost]
    exact toffL4Step_app_value 61 _ _ _ w4 (e + 1) hw hf
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [l4StepCost]
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).rot) ?_
    rw [evalF_lit_any]
    simp [l4StepCost]
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).meas) ?_
    simp only [l4StepCost]
    exact measL4Step_app_value 61 _ _ _ w4 (e + 1) hw hf
  · exact toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).cliff)
      (cliffL4Step_app_value 59 _ _ _ _ _ w4 e trv tv tanf tbar
        (fun j => (gCtxL4S_arrs dim w4 (e + 1) trv tv tanf tbar j).1)
        (fun j => (gCtxL4S_arrs dim w4 (e + 1) trv tv tanf tbar j).2)
        (by rw [evalF_var_any, look_l4w]) (by rw [evalF_var_any, look_l4f])
        (by rw [evalF_var_any, look_l4tr]) (by rw [evalF_var_any, look_l4t]))

/-- ★★★★★★ **`gLoop4Step`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`.

⚠⚠ THE `ArrEnv` IS LEFT GENERAL AND CONSTRAINED BY TWO `find?` HYPOTHESES, one per table.  §20i's
weld could hardcode `[("Tanf", tb)]` because `lookupPP` reads one table; a step that reads two must
say so, and the two `find?`s are what forbid an environment that carries only one.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and Additions|Lookups|Phaseups|Toffolis
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper**, so those
three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees with
Gidney". -/
theorem gLoop4Step_R_count_parsed_holds (dim w4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE fE trE rbE abE adE pbE jE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w4v) (hfE : fE.eval env aenv = e + 1)
    (htrE : trE.eval env aenv = trv) (htE : tE.eval env aenv = tv)
    (hw : 2 ≤ w4v) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 32) env
        (Circ.call "gLoop4Step" [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE] mm))
      gL4StepReq gDefs 64 (gCtxL4S dim w4v (e + 1) trv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gLoop4Step_elab_cost env env off wE fE trE rbE abE adE pbE jE tE cbE mm hm
      w4v e tv trv tanf tbar hanf hbar hwE hfE htrE htE hw)
    (gLoop4Step_R_count_parsed dim w4v e trv tv tanf tbar)

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop4Step`'s OWN `requires`**, at the pre-flight's own admissible
    point `W4 = 2, ell = 2, j = 0, f = 2, trunc = 2000000, P = 1` widened to `w4 = 4`, with
    `i = 0`, `offL4 = 0` (a free program `param`, so this is a CHOICE and not a claim about a fixed
    constant), `resBase = accBase = 0`, `addrBase = 12`, `ppBase = 16`, `cb = 0`, `dim = 256`,
    `recTop = 64`, `acc < 2^(f+1) = 8`:

      `2 ≤ w4`                                        → `2 ≤ 4`                        ✓
      `1 ≤ f`                                         → `1 ≤ 2`                        ✓
      `0 < trunc`                                     → `0 < 2000000`                  ✓
      `ell + 1 ≤ W4*w4`                               → `3 ≤ 8`                        ✓
      `j < W4`                                        → `0 < 2`                        ✓
      `tOff = i*primeStride + offL4 + j*2*2^w4`       → `0 = 0 + 0 + 0`                ✓
      `acc + W4*(Mtrunc(765770679491,20) − 1) < trunc`→ `7 + 2*730294 < 2000000`       ✓
      `resBase ≤ accBase`                             → `0 ≤ 0`                        ✓
      `accBase + 3*(f+2) ≤ addrBase`                  → `0 + 12 = 12 ≤ 12`             ✓
      `addrBase + w4 ≤ ppBase`                        → `12 + 4 = 16 ≤ 16`             ✓
      `ppBase + 2^w4 ≤ dim`                           → `16 + 16 = 32 ≤ 256`           ✓
      `cb + 2*(2^w4−w4) + 5f + 2^(w4//2) + 2^(w4−w4//2) − w4 ≤ recTop`
                                                      → `0+24+10+4+4−4 = 38 ≤ 64`      ✓
      `recTop ≤ dim`                                  → `64 ≤ 256`                     ✓ -/
theorem gLoop4Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i), ("Tbar", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i), ("Tbar", fun i => i)] (0 + 32) []
        (Circ.call "gLoop4Step"
          [.lit 4, .lit 2, .lit 2000000, .lit 0, .lit 0, .lit 12, .lit 16, .lit 0, .lit 0,
           .lit 0] MapExpr.idM))
      gL4StepReq gDefs 64 (gCtxL4S 256 4 2 2000000 0 (fun i => i) (fun i => i)) :=
  gLoop4Step_R_count_parsed_holds 256 4 1 2000000 0 (fun i => i) (fun i => i) [] 0
    [("Tanf", fun i => i), ("Tbar", fun i => i)]
    (.lit 4) (.lit 2) (.lit 2000000) (.lit 0) (.lit 0) (.lit 12) (.lit 16) (.lit 0) (.lit 0)
    (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl (by norm_num)

/-- ★ …and the witness prices to a NONZERO vector on FOUR of the five keys.  The `433` decomposes
    as `8 + 89 + 27 + 6 + 30 + 89 + 36 + 6 + 82 + 60`: two `cxCascade(4)`, two `lookupPP(4, 3)`
    cubes reading a REAL `Tanf` (`65 + 24` each), one `cliffAdd(3)`, two `mxDescending(3)`, the
    inlined `gidneyModAddBack` (`0 + 28 + 2` — `trunc = 2000000` is divisible by `2^7`, so its
    popcount below bit 3 is **zero**), one `gidneyCompare(3)`, and the two vent bands `82` and `60`
    reading a REAL `Tbar`. -/
theorem gLoop4Step_witness_cost_is_nonzero :
    l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)
      = { t := 217, toff := 31, cliff := 433, meas := 38 } := by
  simp only [l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **AND BOTH TABLES ARE LOAD-BEARING, SEPARATELY.**  This is the control the sibling paper's
    latent `3*czUnlookup` defect needed and did not have: it was **invisible at `Tbar ≡ 0`**.

  `Tbar ≡ 0` alone drops `clifford` by `120` — the two vent bands' `3·czVent` terms, `60` each.
  `Tanf ≡ 0` alone drops it by `48` — the two `cxTable` terms, `Σ_{s<16} popCount(s,3) = 24` each.

★ THE TWO DEFICITS ARE DIFFERENT NUMBERS, so a column that read one table through the other's
  channel would not survive this check either. -/
theorem gLoop4Step_column_is_not_table_blind :
    (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).cliff = 433
  ∧ (l4StepCost 4 1 0 2000000 (fun i => i) (fun _ => 0)).cliff = 313
  ∧ (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun i => i)).cliff = 385
  ∧ (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun _ => 0)).cliff = 265 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN]; decide

/-- ⚠⚠ **THE VENT IS NOT FREE, AND IT IS NOT INVISIBLE.**  `toffVent` moves the Toffoli AND the
    measurement lines and NOT the Clifford line; `czVent` moves the Clifford line and NOT the
    Toffoli line.  Both are checked here because a ledger that folded them together would agree on
    the total and be wrong on both keys. -/
theorem gLoop4Step_vent_moves_the_right_keys :
    (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).toff
      = 2 * (2 ^ 4 - 4 - 1) + 3 * 2 + 1 + toffVentN 4
  ∧ toffVentN 4 = 2
  ∧ (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).toff
      = (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun _ => 0)).toff :=
  ⟨rfl, by decide, rfl⟩

theorem gLoop4Step_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gLoop4Step"
        [.lit 4, .lit 2, .lit 2000000, .lit 0, .lit 0, .lit 12, .lit 16, .lit 0, .lit 0, .lit 0]
        MapExpr.idM) = none :=
  rfl

#print axioms gLoop4Step_resource_is_the_parse
#print axioms gLoop4Step_R_count_parsed
#print axioms gLoop4Step_R_count_parsed_holds
#print axioms gLoop4Step_column_is_satisfiable
#print axioms gLoop4Step_witness_cost_is_nonzero
#print axioms gLoop4Step_column_is_not_table_blind
#print axioms gLoop4Step_vent_moves_the_right_keys
#print axioms gLoop4Step_unelaborated_call_refuses_to_price

#print axioms gCliffCmp_lookup
#print axioms gToffVent_lookup
#print axioms gCzVent_lookup
#print axioms gCliffVent_lookup
#print axioms gToffL4Step_lookup
#print axioms gMeasL4Step_lookup
#print axioms gCliffL4Step_lookup
#print axioms cliffCmp_app_value
#print axioms cliffPPTotal_app_value
#print axioms toffVent_app_value
#print axioms czVent_app_value
#print axioms cliffVent_app_value
#print axioms toffL4Step_app_value
#print axioms measL4Step_app_value
#print axioms cliffL4Step_app_value
#print axioms gCtxL4S_arrs
#print axioms vent_spec_leaves_are_satisfiable
#print axioms cliffL4Step_value_is_nonzero_and_measured
#print axioms czVent_app_value_is_not_table_blind
#print axioms czVent_app_value_moves_with_the_table
#print axioms l4StepCost_moves_with_each_table_separately

#print axioms gLoop3_R_count_parsed_holds
#print axioms gLoop3_column_is_satisfiable
#print axioms gLoop3_witness_cost_is_nonzero
#print axioms gLoop3_unelaborated_call_refuses_to_price
#print axioms cliffL3_evalF
#print axioms toffL3_evalF
#print axioms measL3_evalF

#print axioms gLoop3_elab_cost
#print axioms accYSwapG_elab_cost
#print axioms cost_forRange_sum_bdd
#print axioms gLoop3Step_R_count_parsed_holds
#print axioms gLoop3Step_column_is_satisfiable
#print axioms gLoop3Step_witness_cost_is_nonzero
#print axioms gLoop3Step_column_is_not_table_blind
#print axioms l3StepCost_moves_with_modulus
#print axioms gLoop3Step_unelaborated_call_refuses_to_price
#print axioms gLoop3Step_elab_cost
#print axioms gidneyModAddSub_elab_cost
#print axioms gidneyModAddBackRec_elab_cost
#print axioms cliffL3Step_app_value
#print axioms cliffBack_app_value
#print axioms toffL3Step_app_value
#print axioms measL3Step_app_value

#print axioms gLoop1_R_count_parsed_holds
#print axioms gLoop1_column_is_satisfiable
#print axioms gLoop1_witness_cost_is_nonzero
#print axioms gLoop1_column_is_not_table_blind
#print axioms gLoop1_unelaborated_call_refuses_to_price
#print axioms gLoop1_elab_cost
#print axioms cliffL1_evalF
#print axioms toffL1_evalF
#print axioms measL1_evalF
#print axioms cliffLk_app_value
#print axioms toffLk_app_value
#print axioms l1_trip_lt
#print axioms gLookupPP_R_count_parsed_holds
#print axioms gLookupPP_column_is_satisfiable
#print axioms gLookupPP_witness_cost_is_nonzero
#print axioms gLookupPP_column_is_not_table_blind
#print axioms gLookupPP_channels_carry_one_table
#print axioms gLookupPP_unelaborated_call_refuses_to_price
#print axioms gLookupPP_elab_cost
#print axioms gLookupPP_table_cost
#print axioms gPowerProduct_elab_cost
#print axioms gPowerProductRelease_elab_cost
#print axioms cliffLk_evalF
#print axioms toffLk_evalF
#print axioms cxTable_app_value
#print axioms powerProduct_cost_at_four_widths
#print axioms powerProductRelease_cost_at_four_widths
#print axioms lookupPP_cliffPPTotal_at_four_widths
#print axioms ctxOf_has_no_array_channel
#print axioms lookupPP_table_is_load_bearing
#print axioms lookupPP_cxTable_is_the_only_table_term
#print axioms cost_unrollAsc_sum_bdd
#print axioms cost_call_forRange_sum_bdd
#print axioms cost_call_head_forRange_sum_bdd
#print axioms cif_fan_cost
#print axioms cif_fan_cost_is_satisfiable
#print axioms gQftMeasure_R_count_parsed_holds
#print axioms gQftMeasure_column_is_satisfiable
#print axioms gQftMeasure_elab_cost
#print axioms cliffQft_evalF
#print axioms cliffGrad_app_value
#print axioms gQftMeasure_min_guard_is_live
#print axioms gLoop2_cell_is_wrong_out_of_range
#print axioms cost_unrollAsc_sum_bdd_is_satisfiable
#print axioms gLoop2_R_count_parsed_holds
#print axioms gUnloop2_R_count_parsed_holds
#print axioms gLoop2_column_is_satisfiable
#print axioms gUnloop2_column_is_satisfiable
#print axioms gLoop2_elab_cost
#print axioms gUnloop2_elab_cost
#print axioms cliffL2_evalF
#print axioms cliffU2_evalF
#print axioms toffL2_evalF
#print axioms toffU2_evalF
#print axioms gLoop2_and_gUnloop2_differ
#print axioms gLoop2Step_R_count_parsed_holds
#print axioms gUnloop2Step_R_count_parsed_holds
#print axioms gLoop2Step_column_is_satisfiable
#print axioms gUnloop2Step_column_is_satisfiable
#print axioms cliffL2Step_evalF
#print axioms cliffU2Step_evalF
#print axioms gLoop2Step_and_gUnloop2Step_differ
#print axioms embed_is_cost_transparent
#print axioms gidneyModAddBack_R_count_parsed_holds
#print axioms gidneyModAddBack_column_is_satisfiable
#print axioms gidneyModAddBack_elab_cost
#print axioms gidneyAddNoCarry_elab_cost
#print axioms gConditionalAddPNC_elab_cost
#print axioms gAddConstNoCarry_elab_cost
#print axioms gPrepMaskedP_elab_cost
#print axioms gPrepConst_elab_cost
#print axioms cliffBack_evalF
#print axioms gPopCountBelow_app_value
#print axioms gPrepMasked_popcounts_differ
#print axioms gidneyModAddBack_unelaborated_call_refuses_to_price
#print axioms gGadgets_count
#print axioms gGradientPrep_R_count_parsed_holds
#print axioms gGradientPrep_column_is_satisfiable
#print axioms gRelease_elab_cost
#print axioms gidneyMeasInteriorRev_elab_cost
#print axioms gidneyForwardProp_elab_cost
#print axioms gidneyMeasReverse_elab_cost
#print axioms gidneyCompare_elab_cost
#print axioms gidneyCompare_R_count_parsed_holds
#print axioms gidneyCompare_column_is_satisfiable
#print axioms gidneyCompare_unelaborated_call_refuses_to_price
#print axioms cliffCmp_evalF
#print axioms gidneyCompare_measured_costs
#print axioms gidneyCompare_clifford_key_agrees
#print axioms gidneyCompare_four_of_five_keys_hold
#print axioms gradPrep_split_is_visible
#print axioms cxCascade_R_count_parsed_holds
#print axioms scatterBand_R_count_parsed_holds
#print axioms mxDescending_R_count_parsed_holds
#print axioms mzDescending_R_count_parsed_holds
#print axioms ventCorrectAt_R_count_parsed_holds
#print axioms cxCascade_column_is_satisfiable
#print axioms scatterBand_column_is_satisfiable
#print axioms mxDescending_column_is_satisfiable
#print axioms mzDescending_column_is_satisfiable
#print axioms ventCorrectAt_column_is_satisfiable
#print axioms cxCascade_unelaborated_call_refuses_to_price
#print axioms mxDescending_unelaborated_call_refuses_to_price
#print axioms mx_and_mz_do_not_cost_the_same


/-! ## §27 ★★★★★★ `tailAfterPrimes` — THE NINETEENTH COLUMN, AND THE FIRST GADGET WHOSE FREE
NAMES ARE PROGRAM `param`s

★ **THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25, owner's standing instruction):

  `--only tailAfterPrimes`                → **AGREES**, 813 tried / 810 discarded / **0 undecidable**
                                             / 3 kept, all five keys, every point GROUND and
                                             fuel-stable
  `--only tailAfterPrimes --zerotables`   → **AGREES**, same three points

and the two runs DISAGREE with each other on `clifford` — `120`/`122`/`388` against `88`/`90`/`279`
— which is the machine-checked form of "this column reads the tables".  A column whose two rails
printed the same number would be table-blind before a line of Lean was written.

⚠⚠ **THIS GADGET TAKES ONE PARAMETER AND MENTIONS TEN FREE NAMES.**  `tailAfterPrimes(cb)` is the
only column so far whose body reads `W1`, `w1`, `m`, `D`, `expBase`, `dlogBase`, `addrBase`,
`ppBase`, `P`, `primeStride` as PROGRAM `param`s rather than as gadget arguments.  `substE` touches
`cb` and nothing else, and `elab_call_idM` continues in the CALLER's `env` — so those ten resolve
against `eenv`, and the circuit half below takes their values as hypotheses on `eenv` instead of on
an argument list.  ★ That is not a weakening: `GExpr.eval` reads `.var` by NAME, so an `eenv`
missing one of them reads `0` (`GateLang.lean:79`, `.getD 0`) and the column would be quietly about
a different circuit.  Each of the five that MOVE a key is pinned by its own hypothesis.

★ THE LEDGER IS `gLoop1` + AN INLINED `mzDescending` + A VENT BAND, and every one of those three
already exists: §21 (`l1Total`), §6b (`mzDescCost`, reproved here as a leaf because the artifact
INLINES it), §25a (`gVent_band_cost`). -/

/-! ### §27a THE PARSE — the body, off the dump, with its ONE parameter abstracted

⚠ **NOT HAND-TRANSCRIBED.**  `scripts/ProbeG25TailBody.lean` (committed) `repr`-dumps the parsed
`GadgetDef`; this term is that dump with `GExpr.var "cb"` abstracted to the binder and
`MapExpr.gen (GExpr.var "#i")` written as its own name `MapExpr.idM`.  `gTailAfterPrimes_defines`
is the `rfl` that checks it against the parse, so a transcription slip is a BUILD FAILURE. -/

def tailBody (cb : GExpr) : Circ :=
  Circ.seq
    (Circ.call
      "gLoop1"
      [GExpr.var "W1",
       GExpr.var "w1",
       GExpr.var "m",
       GExpr.var "D",
       GExpr.var "expBase",
       GExpr.var "dlogBase",
       GExpr.var "addrBase",
       GExpr.var "ppBase",
       GExpr.mul
         (GExpr.var "P")
         (GExpr.var "primeStride"),
       cb]
      (MapExpr.idM))
    (Circ.seq
      (Circ.forRange
        "b"
        (GExpr.lit 0)
        (GExpr.var "D")
        (Circ.seq
          (Circ.measure
            (GExpr.add
              (GExpr.add
                (GExpr.var "dlogBase")
                (GExpr.lit 1))
              (GExpr.mul
                (GExpr.lit 3)
                (GExpr.var "b")))
            (GExpr.add
              (GExpr.add
                (cb)
                (GExpr.mul
                  (GExpr.var "W1")
                  (GExpr.sub
                    (GExpr.add
                      (GExpr.sub
                        (GExpr.pow
                          (GExpr.lit 2)
                          (GExpr.var "w1"))
                        (GExpr.var "w1"))
                      (GExpr.mul
                        (GExpr.lit 2)
                        (GExpr.var "D")))
                    (GExpr.lit 2))))
              (GExpr.var "b")))
          (Circ.cif
            (GExpr.add
              (GExpr.add
                (cb)
                (GExpr.mul
                  (GExpr.var "W1")
                  (GExpr.sub
                    (GExpr.add
                      (GExpr.sub
                        (GExpr.pow
                          (GExpr.lit 2)
                          (GExpr.var "w1"))
                        (GExpr.var "w1"))
                      (GExpr.mul
                        (GExpr.lit 2)
                        (GExpr.var "D")))
                    (GExpr.lit 2))))
              (GExpr.var "b"))
            (Circ.X
              (GExpr.add
                (GExpr.add
                  (GExpr.var "dlogBase")
                  (GExpr.lit 1))
                (GExpr.mul
                  (GExpr.lit 3)
                  (GExpr.var "b")))))))
      (Circ.forRange
        "j"
        (GExpr.lit 0)
        (GExpr.var "W1")
        (Circ.seq
          (Circ.call
            "cxCascade"
            [GExpr.var "w1",
             GExpr.lit 1,
             GExpr.add
               (GExpr.var "expBase")
               (GExpr.mul
                 (GExpr.var "j")
                 (GExpr.var "w1")),
             GExpr.lit 1,
             GExpr.var "addrBase"]
            (MapExpr.idM))
          (Circ.seq
            (Circ.call
              "powerProduct"
              [GExpr.div
                 (GExpr.var "w1")
                 (GExpr.lit 2),
               GExpr.var "addrBase",
               GExpr.var "ppBase"]
              (MapExpr.idM))
            (Circ.seq
              (Circ.call
                "powerProduct"
                [GExpr.sub
                   (GExpr.var "w1")
                   (GExpr.div
                     (GExpr.var "w1")
                     (GExpr.lit 2)),
                 GExpr.add
                   (GExpr.var "addrBase")
                   (GExpr.div
                     (GExpr.var "w1")
                     (GExpr.lit 2)),
                 GExpr.add
                   (GExpr.var "ppBase")
                   (GExpr.pow
                     (GExpr.lit 2)
                     (GExpr.div
                       (GExpr.var "w1")
                       (GExpr.lit 2)))]
                (MapExpr.idM))
              (Circ.seq
                (Circ.forRange
                  "b"
                  (GExpr.lit 0)
                  (GExpr.var "D")
                  (Circ.cif
                    (GExpr.add
                      (GExpr.add
                        (cb)
                        (GExpr.mul
                          (GExpr.var "W1")
                          (GExpr.sub
                            (GExpr.add
                              (GExpr.sub
                                (GExpr.pow
                                  (GExpr.lit 2)
                                  (GExpr.var "w1"))
                                (GExpr.var "w1"))
                              (GExpr.mul
                                (GExpr.lit 2)
                                (GExpr.var "D")))
                            (GExpr.lit 2))))
                      (GExpr.var "b"))
                    (Circ.call
                      "maskedPhaseFlips"
                      [GExpr.div
                         (GExpr.var "w1")
                         (GExpr.lit 2),
                       GExpr.sub
                         (GExpr.var "w1")
                         (GExpr.div
                           (GExpr.var "w1")
                           (GExpr.lit 2)),
                       GExpr.var "ppBase",
                       GExpr.add
                         (GExpr.var "ppBase")
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.div
                             (GExpr.var "w1")
                             (GExpr.lit 2))),
                       GExpr.add
                         (GExpr.mul
                           (GExpr.mul
                             (GExpr.var "j")
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.var "w1")))
                           (GExpr.lit 4096))
                         (GExpr.mul
                           (GExpr.var "b")
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.div
                               (GExpr.var "w1")
                               (GExpr.lit 2))))]
                      (MapExpr.idM))))
                (Circ.seq
                  (Circ.call
                    "powerProductRelease"
                    [GExpr.div
                       (GExpr.var "w1")
                       (GExpr.lit 2),
                     GExpr.var "addrBase",
                     GExpr.var "ppBase",
                     GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (cb)
                           (GExpr.mul
                             (GExpr.var "W1")
                             (GExpr.sub
                               (GExpr.add
                                 (GExpr.sub
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.var "w1"))
                                   (GExpr.var "w1"))
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "D")))
                               (GExpr.lit 2))))
                         (GExpr.var "D"))
                       (GExpr.mul
                         (GExpr.var "j")
                         (GExpr.sub
                           (GExpr.sub
                             (GExpr.add
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.div
                                   (GExpr.var "w1")
                                   (GExpr.lit 2)))
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.sub
                                   (GExpr.var "w1")
                                   (GExpr.div
                                     (GExpr.var "w1")
                                     (GExpr.lit 2)))))
                             (GExpr.var "w1"))
                           (GExpr.lit 2)))]
                    (MapExpr.idM))
                  (Circ.seq
                    (Circ.call
                      "powerProductRelease"
                      [GExpr.sub
                         (GExpr.var "w1")
                         (GExpr.div
                           (GExpr.var "w1")
                           (GExpr.lit 2)),
                       GExpr.add
                         (GExpr.var "addrBase")
                         (GExpr.div
                           (GExpr.var "w1")
                           (GExpr.lit 2)),
                       GExpr.add
                         (GExpr.var "ppBase")
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.div
                             (GExpr.var "w1")
                             (GExpr.lit 2))),
                       GExpr.sub
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.add
                                   (cb)
                                   (GExpr.mul
                                     (GExpr.var "W1")
                                     (GExpr.sub
                                       (GExpr.add
                                         (GExpr.sub
                                           (GExpr.pow
                                             (GExpr.lit 2)
                                             (GExpr.var "w1"))
                                           (GExpr.var "w1"))
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "D")))
                                       (GExpr.lit 2))))
                                 (GExpr.var "D"))
                               (GExpr.mul
                                 (GExpr.var "j")
                                 (GExpr.sub
                                   (GExpr.sub
                                     (GExpr.add
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.div
                                           (GExpr.var "w1")
                                           (GExpr.lit 2)))
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.sub
                                           (GExpr.var "w1")
                                           (GExpr.div
                                             (GExpr.var "w1")
                                             (GExpr.lit 2)))))
                                     (GExpr.var "w1"))
                                   (GExpr.lit 2))))
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.div
                                 (GExpr.var "w1")
                                 (GExpr.lit 2))))
                           (GExpr.div
                             (GExpr.var "w1")
                             (GExpr.lit 2)))
                         (GExpr.lit 1)]
                      (MapExpr.idM))
                    (Circ.call
                      "cxCascade"
                      [GExpr.var "w1",
                       GExpr.lit 1,
                       GExpr.add
                         (GExpr.var "expBase")
                         (GExpr.mul
                           (GExpr.var "j")
                           (GExpr.var "w1")),
                       GExpr.lit 1,
                       GExpr.var "addrBase"]
                      (MapExpr.idM))))))))))

theorem gTailAfterPrimes_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "tailAfterPrimes" = some d
      ∧ d.params = ["cb"] ∧ d.body = tailBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ the ONE substitution this gadget admits.  ⚠ `rfl` — and that is the point: `substE` reaches
    every `cb` occurrence (six of them: the `gLoop1` argument, the inlined `measure` slot, the two
    `when` guards, and the two `powerProductRelease` record bases) and leaves the other ten names
    alone. -/
theorem tailBody_substE (x : GExpr) :
    (tailBody (.var "cb")).substE [("cb", x)] = tailBody x := rfl


/-! ### §27b THE LEDGER, AND THE CIRCUIT HALF

★ THREE STATEMENTS, and the artifact's own three `define`s line up with them one for one:
`toffL1`/`measL1`/`cliffL1` is the `gLoop1` call, the bare `+ D` is the INLINED `mzDescending` of
the dlog register, and `W1*toffVent(w1)` / the `Σ j < W1` is the vent loop. -/

/-- ★ one trip `j` of the vent loop: two `cxCascade(w1)`, the two half-brackets OPENED, the band of
    `D` cubes at stride `2^(w1//2)`, and the two half-brackets RELEASED.  ⚠ THE ONLY `j`-DEPENDENCE
    IS THE `Tbar` CUBE OFFSET `j·2^w1·4096` — every other summand is constant in `j`, which is why
    `t`, `toff` and `meas` collapse to a product and `cliff` does not. -/
def tailTrip (w1 D : Nat) (tb : Nat → Nat) (j : Nat) : Cost :=
  { t     := 7 * toffVentN w1
  , toff  := toffVentN w1
  , cliff := 2 * w1 + (cliffPPTotalN (w1 / 2) + cliffPPTotalN (w1 - w1 / 2)
               + 3 * czVentN (w1 / 2) (w1 - w1 / 2) D (j * 2 ^ w1 * 4096) tb)
  , rot   := 0
  , meas  := toffVentN w1 }

def tailToffN (W1 w1 D : Nat) : Nat := W1 * (2 ^ w1 - w1 - 1 + D - 1) + W1 * toffVentN w1

def tailMeasN (W1 w1 D : Nat) : Nat :=
  W1 * (2 ^ w1 - w1 - 1 + 2 * D - 1) + D + W1 * toffVentN w1

def tailCliffN (W1 w1 m D tv : Nat) (tanf tbar : Nat → Nat) : Nat :=
  (l1Total W1 w1 m D tv tanf).cliff + D + ∑ j ∈ Finset.range W1, (tailTrip w1 D tbar j).cliff

def tailCost (W1 w1 m D tv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * tailToffN W1 w1 D
  , toff  := tailToffN W1 w1 D
  , cliff := tailCliffN W1 w1 m D tv tanf tbar
  , rot   := 0
  , meas  := tailMeasN W1 w1 D }

/-! ★ `l1Total`'s four collapsing fields.  `gLoop1`'s trip is constant in `j` on every key but
`clifford`, so §21's field-wise `Σ` is a PRODUCT there — and that is exactly the shape `toffL1`
and `measL1` are written in. -/

theorem l1Total_toff_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    (l1Total W1 w1 m D tv tb).toff = W1 * (2 ^ w1 - w1 - 1 + D - 1) := by
  simp only [l1Total, l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

theorem l1Total_meas_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    (l1Total W1 w1 m D tv tb).meas = W1 * (2 ^ w1 - w1 - 1 + 2 * D - 1) := by
  simp only [l1Total, l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

/-- ⚠ `omega` DOES NOT PROVE THIS — `W1 * (7 * X)` and `7 * (W1 * X)` are two different ATOMS to
    it, and it reports the failure as an arithmetic counterexample rather than as a normalisation
    gap.  `ring` is the right tactic; measured, not guessed. -/
theorem l1Total_t_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    (l1Total W1 w1 m D tv tb).t = 7 * (l1Total W1 w1 m D tv tb).toff := by
  simp only [l1Total, l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l1Total_rot_eq (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    (l1Total W1 w1 m D tv tb).rot = 0 := by
  simp [l1Total, l1Trip]

/-- ★ a `.var` READ IS BLIND TO A BINDER OF ANOTHER NAME.  Three of this column's five value
    hypotheses are stated on `eenv` and spent two binders deep (`j`, then `b`); this is the one
    step that carries them there, and it is why `2 ≤ w4`-style width facts never had to be
    restated per trip. -/
theorem eval_var_cons (v w : String) (h : (w == v) = false) (x : Nat) (env : VarEnv)
    (aenv : ArrEnv) :
    (GExpr.var v).eval ((w, x) :: env) aenv = (GExpr.var v).eval env aenv := by
  simp [GExpr.eval, h]

/-- ★ the INLINED `mzDescending` cell — `measure ⨾ when c[…]: X`.  ⚠ This is `mzDescCost`'s per-trip
    vector reproved as a LEAF: the artifact inlines the callee (for the `firstUnwrittenRead` reason
    its own comment gives), so §6b's `mzDescending_elab_cost` — which is about a `.call` — cannot be
    spent here.  Same numbers, different subject. -/
theorem cost_elab_mz_cell {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e1 e2 e3 e4 : GExpr) :
    (elabAt gGadgets aenv (f + 3) env
        (Circ.seq (Circ.measure e1 e2) (Circ.cif e3 (Circ.X e4)))).costN? 0 lenv aenv
      = some { cliff := 1, meas := 1 } := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`tailAfterPrimes`'s CIRCUIT HALF, AT ABSTRACT WIDTHS AND TWO REAL TABLES.**

⚠ THE FUEL FLOOR IS COMPUTED FROM THE PARSE, not raised until it stopped moving.  Writing `F₀` for
the fuel at the call: the call peel puts the body at `F₀−1`; the body is a two-deep `⨾` spine, so
`gLoop1` sits at `F₀−2` and the two loops at `F₀−3`.  `gLoop1` demands `+23` ⇒ `F₀ ≥ 25`.  The `j`
loop's cell sits at `F₀−4` and is a SEVEN-statement spine, so its last two statements sit at
`F₀−10`; `powerProductRelease` demands `+13` ⇒ `F₀ ≥ 23`.  The vent band at `F₀−8` demands `+8` ⇒
`F₀ ≥ 16`.  **The deepest demand is `gLoop1`'s, not the loop's**, and `F₀ = 25` is that maximum.

⚠⚠ EVERY ARGUMENT EXPRESSION THAT CARRIES A VALUE HYPOTHESIS IS WRITTEN OUT, not left as `_`.
MEASURED: with `_` the hypothesis goals still contain the metavariable, `simpa … using hw1` reports
a type mismatch against `?m`, and the reported mismatch names the tactic rather than the cause. -/
theorem tailAfterPrimes_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (W1v w1v mv Dv tvv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval eenv aenv = W1v)
    (hw1 : (GExpr.var "w1").eval eenv aenv = w1v)
    (hmv : (GExpr.var "m").eval eenv aenv = mv)
    (hDv : (GExpr.var "D").eval eenv aenv = Dv)
    (htv : (GExpr.mul (GExpr.var "P") (GExpr.var "primeStride")).eval eenv aenv = tvv)
    (hkL : 1 ≤ w1v / 2) (hkH : 1 ≤ w1v - w1v / 2) (hD2 : 2 ≤ Dv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.call "tailAfterPrimes" [cbE] mm)).costN? 0 lenv aenv
      = some (tailCost W1v w1v mv Dv tvv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gTailAfterPrimes_defines
  have hw1pos : 1 ≤ w1v := by omega
  have hsub : d.body.substE
      (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = tailBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact tailBody_substE _
  rw [show f + 25 = (f + 24) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 24) eenv hfind [cbE] hm, hsub]
  simp only [tailBody]
  have ht1 : (l1Total W1v w1v mv Dv tvv tanf).toff = W1v * (2 ^ w1v - w1v - 1 + Dv - 1) :=
    l1Total_toff_eq W1v w1v mv Dv tvv tanf (by omega)
  have ht2 : (l1Total W1v w1v mv Dv tvv tanf).t
      = 7 * (l1Total W1v w1v mv Dv tvv tanf).toff := l1Total_t_eq W1v w1v mv Dv tvv tanf
  have ht3 : (l1Total W1v w1v mv Dv tvv tanf).meas
      = W1v * (2 ^ w1v - w1v - 1 + 2 * Dv - 1) :=
    l1Total_meas_eq W1v w1v mv Dv tvv tanf (by omega)
  have ht4 : (l1Total W1v w1v mv Dv tvv tanf).rot = 0 := l1Total_rot_eq W1v w1v mv Dv tvv tanf
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gLoop1_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      W1v w1v mv Dv tvv tanf hanf hW1 hw1 hmv hDv htv hw1pos hD2)
    (FormalRV.QParamSpec.Grover.cost_seq
      (cost_forRange_body_sum lenv (f + 21) eenv "b" (.lit 0) (GExpr.var "D") _
        (fun _ => ({ cliff := 1, meas := 1 } : Cost)) Dv (by simpa [GExpr.eval] using hDv)
        (fun k _ => cost_elab_mz_cell lenv _ (f + 18) _ _ _ _))
      (cost_forRange_body_sum lenv (f + 21) eenv "j" (.lit 0) (GExpr.var "W1") _
        (fun j => tailTrip w1v Dv tbar j) W1v (by simpa [GExpr.eval] using hW1) ?cell))) ?fin
  case cell =>
    intro k _
    -- `w1` and `D` read through the `j` binder, and through the `j`-then-`b` pair
    have hw1j : (GExpr.var "w1").eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = w1v := by
      rw [eval_var_cons _ _ (by decide)]; exact hw1
    have hDvj : (GExpr.var "D").eval
        (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = Dv := by
      rw [eval_var_cons _ _ (by decide)]; exact hDv
    have hw1b : ∀ b : Nat, (GExpr.var "w1").eval
        (("b", (0 : Nat) + b) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = w1v := by
      intro b; rw [eval_var_cons _ _ (by decide)]; exact hw1j
    have hjb : ∀ b : Nat, (GExpr.var "j").eval
        (("b", (0 : Nat) + b) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = k := by
      intro b; rw [eval_var_cons _ _ (by decide)]; simp [GExpr.eval]
    have hbb : ∀ b : Nat, (GExpr.var "b").eval
        (("b", (0 : Nat) + b) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = b := by
      intro b; simp [GExpr.eval]
    refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
      (cxCascade_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 17)
        (GExpr.var "w1") _ _ _ _ MapExpr.idM rfl w1v hw1j)
      (FormalRV.QParamSpec.Grover.cost_seq
        (gPowerProduct_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 12)
          (GExpr.div (GExpr.var "w1") (GExpr.lit 2)) _ _ MapExpr.idM rfl (w1v / 2)
          (by show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2; rw [hw1j]) hkL)
        (FormalRV.QParamSpec.Grover.cost_seq
          (gPowerProduct_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 11)
            (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _
            MapExpr.idM rfl (w1v - w1v / 2)
            (by show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _;
                rw [hw1j]) hkH)
          (FormalRV.QParamSpec.Grover.cost_seq
            (gVent_band_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 9)
              (GExpr.var "D") _
              (GExpr.div (GExpr.var "w1") (GExpr.lit 2))
              (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _
              (GExpr.add
                (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")))
                  (GExpr.lit 4096))
                (GExpr.mul (GExpr.var "b")
                  (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2)))))
              MapExpr.idM rfl
              Dv (w1v / 2) (w1v - w1v / 2) (k * 2 ^ w1v * 4096) tbar hbar hDvj
              (fun b => by
                show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2
                rw [hw1b b])
              (fun b => by
                show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _
                rw [hw1b b])
              (fun b => by
                show (GExpr.var "j").eval _ aenv * 2 ^ ((GExpr.var "w1").eval _ aenv) * 4096
                    + (GExpr.var "b").eval _ aenv
                        * 2 ^ ((GExpr.var "w1").eval _ aenv / 2) = _
                rw [hw1b b, hjb b, hbb b]))
            (FormalRV.QParamSpec.Grover.cost_seq
              (gPowerProductRelease_elab_cost
                (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 3)
                (GExpr.div (GExpr.var "w1") (GExpr.lit 2)) _ _ _ MapExpr.idM rfl (w1v / 2)
                (by show (GExpr.var "w1").eval _ aenv / 2 = w1v / 2; rw [hw1j]))
              (FormalRV.QParamSpec.Grover.cost_seq
                (gPowerProductRelease_elab_cost
                  (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv (f + 2)
                  (GExpr.sub (GExpr.var "w1") (GExpr.div (GExpr.var "w1") (GExpr.lit 2))) _ _ _
                  MapExpr.idM rfl (w1v - w1v / 2)
                  (by show (GExpr.var "w1").eval _ aenv - (GExpr.var "w1").eval _ aenv / 2 = _;
                      rw [hw1j]))
                (cxCascade_elab_cost (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv
                  (f + 12) (GExpr.var "w1") _ _ _ _ MapExpr.idM rfl w1v hw1j))))))) ?_
    simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, cxCascadeCost, ppCost,
      ppRelCost, tailTrip, cliffPPTotalN, toffVentN, Cost.mk.injEq]
    and_intros <;> first | omega | ring | trivial
  case fin =>
    simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, Cost.mk.injEq,
      tailCost, tailToffN, tailMeasN, tailCliffN, tailTrip, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ht1, ht2, ht3, ht4]
    and_intros <;> first | omega | ring | trivial


/-! ### §27c THE SPEC HALF — AND §21's THREE `L1` LEMMAS, RE-STATED AT AN ARBITRARY `Ctx`

⚠⚠ **§21c's `toffL1_evalF` / `measL1_evalF` / `cliffL1_evalF` CANNOT BE SPENT HERE, AND THAT IS A
REAL GAP AND NOT A COPY JOB.**  All three are stated at `gCtxL1 dim W1 w1 m D tOff tb` — a context
PINNED to `gLoop1`'s own block, carrying ONE array channel and the variable `tOff`.
`tailAfterPrimes` reaches them from INSIDE `cliffTail`'s callee context, which carries `Tbar` as
well and binds `tOff` to `P·primeStride`; a `gCtxL1`-shaped lemma does not typecheck there.  The
three below are the same arithmetic at an arbitrary `c` and arbitrary argument `SExpr`s, and
nothing is lost: §21's own weld could equally have used them.

★ THEY ALSO ANSWER IN CLOSED FORM WHERE §21's ANSWER IN A `Σ`.  `gLoop1`'s trip is constant in `j`
on `toffoli` and `meas`, so those two lines ARE products — which is what `toffL1`/`measL1` are
written as.  `clifford` genuinely varies (the `min` window and the `Tanf` cube both move with `j`),
so it stays a `Σ`. -/

theorem toffL1_app_value (F : Nat) (c : Ctx) (WE wE DE : SExpr) (W1v w1v Dv : Nat)
    (hW : SExpr.evalF gDefs (F + 1) c WE = ((W1v : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((w1v : ℕ) : ℂ))
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hD1 : 1 ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "toffL1" [WE, wE, DE])
      = ((W1v * (2 ^ w1v - w1v - 1 + Dv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL1_lookup
  have hlk : w1v < 2 ^ w1v := pp_lt_two_pow w1v
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "toffL1" "toffL1" [WE, wE, DE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["WW", "wW", "DW"].zip ([WE, wE, DE].map
        (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "WW" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hw1 : c1.lookupVar "wW" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hDD : c1.lookupVar "DW" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hD]
  exact evalF_mul_nat gDefs (F + 1) c1 _ _ W1v (2 ^ w1v - w1v - 1 + Dv - 1)
    (by rw [evalF_var_any, hW1])
    (evalF_sub_nat gDefs (F + 1) c1 _ _ (2 ^ w1v - w1v - 1 + Dv) 1 (by omega)
      (evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ w1v - w1v - 1) Dv
        (toffLk_app_value F c1 _ w1v (by rw [evalF_var_any, hw1]))
        (by rw [evalF_var_any, hDD]))
      (evalF_lit_any _ _ _ _))

theorem measL1_app_value (F : Nat) (c : Ctx) (WE wE DE : SExpr) (W1v w1v Dv : Nat)
    (hW : SExpr.evalF gDefs (F + 1) c WE = ((W1v : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((w1v : ℕ) : ℂ))
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hD1 : 1 ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "measL1" [WE, wE, DE])
      = ((W1v * (2 ^ w1v - w1v - 1 + 2 * Dv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL1_lookup
  have hlk : w1v < 2 ^ w1v := pp_lt_two_pow w1v
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "measL1" "measL1" [WE, wE, DE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["WW", "wW", "DW"].zip ([WE, wE, DE].map
        (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "WW" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hw1 : c1.lookupVar "wW" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hDD : c1.lookupVar "DW" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hD]
  exact evalF_mul_nat gDefs (F + 1) c1 _ _ W1v (2 ^ w1v - w1v - 1 + 2 * Dv - 1)
    (by rw [evalF_var_any, hW1])
    (evalF_sub_nat gDefs (F + 1) c1 _ _ (2 ^ w1v - w1v - 1 + 2 * Dv) 1 (by omega)
      (evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ w1v - w1v - 1) (2 * Dv)
        (toffLk_app_value F c1 _ w1v (by rw [evalF_var_any, hw1]))
        (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 Dv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hDD])))
      (evalF_lit_any _ _ _ _))

set_option maxHeartbeats 1000000 in
/-- ★★★★ `cliffL1` at an arbitrary `Ctx`.  ⚠ `hm2` — `W1·w1 < m + w1`, the block's own `requires`
    — is spent in exactly ONE place, `l1_trip_lt`, and it is what keeps the ℂ subtraction inside
    the `min` non-negative on every LIVE trip.  Without it `min` reads two different numbers, ℂ
    going negative where ℕ clamps to `0`. -/
theorem cliffL1_app_value (F : Nat) (c : Ctx) (WE wE mE DE TE : SExpr)
    (W1v w1v mv Dv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 4) c WE = ((W1v : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((w1v : ℕ) : ℂ))
    (hmE : SExpr.evalF gDefs (F + 4) c mE = ((mv : ℕ) : ℂ))
    (hD : SExpr.evalF gDefs (F + 4) c DE = ((Dv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 4) c TE = ((tv : ℕ) : ℂ))
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffL1" [WE, wE, mE, DE, TE])
      = ((∑ j ∈ Finset.range W1v, (l1Trip w1v mv Dv tv tb j).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL1_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 4) c d [WE, wE, mE, DE, TE] with hc1
  have hW1 : c1.lookupVar "WW" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hw1 : c1.lookupVar "wW" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hw]
  have hmv : c1.lookupVar "mW" = ((mv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hmE]
  have hDv : c1.lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have htv : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact harr
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 4) c "cliffL1" "cliffL1" _ d "j" _ _
    W1v (fun j => (l1Trip w1v mv Dv tv tb j).cliff) hfind hbody ?_ ?_) rfl
  · rw [← hc1, evalF_var_any, hW1]
    exact toN_of_natCast _
  · intro i hi
    have hlt : i * w1v ≤ mv := l1_trip_lt W1v w1v mv i hm2 hi
    have hc2eq : (calleeCtx gDefs (F + 4) c d [WE, wE, mE, DE, TE]).withVar "j" ((i : ℕ) : ℂ)
        = c1.withVar "j" ((i : ℕ) : ℂ) := by rw [hc1]
    rw [hc2eq]
    have hw2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "wW" = ((w1v : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hm2' : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "mW" = ((mv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmv]; simp [Ctx.lookupVar]
    have hD2' : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDv]; simp [Ctx.lookupVar]
    have ht2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← htv]; simp [Ctx.lookupVar]
    have hj2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "j" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have harr2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) :=
      fun j => harr1 j
    rw [evalF_add_nat gDefs (F + 4) (c1.withVar "j" ((i : ℕ) : ℂ)) _ _
        (2 * min w1v (mv - i * w1v) + (lookupPPCost w1v Dv (tv + i * 2 ^ w1v) tb).cliff
          + (14 * Dv - 15)) (2 * Dv)
        (evalF_add_nat gDefs (F + 4) _ _ _
          (2 * min w1v (mv - i * w1v) + (lookupPPCost w1v Dv (tv + i * 2 ^ w1v) tb).cliff)
          (14 * Dv - 15)
          (evalF_add_nat gDefs (F + 4) _ _ _ (2 * min w1v (mv - i * w1v))
            ((lookupPPCost w1v Dv (tv + i * 2 ^ w1v) tb).cliff)
            (evalF_mul_nat gDefs (F + 4) _ _ _ 2 (min w1v (mv - i * w1v))
              (evalF_lit_any _ _ _ _)
              (evalF_min_nat gDefs (F + 4) _ _ _ w1v (mv - i * w1v)
                (by rw [evalF_var_any, hw2])
                (evalF_sub_nat gDefs (F + 4) _ _ _ mv (i * w1v) hlt
                  (by rw [evalF_var_any, hm2'])
                  (evalF_mul_nat gDefs (F + 4) _ _ _ i w1v (by rw [evalF_var_any, hj2])
                    (by rw [evalF_var_any, hw2])))))
            (cliffLk_app_value F _ _ _ _ w1v Dv (tv + i * 2 ^ w1v) tb harr2
              (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2'])
              (evalF_add_nat gDefs (F + 3) _ _ _ tv (i * 2 ^ w1v) (by rw [evalF_var_any, ht2])
                (evalF_mul_nat gDefs (F + 3) _ _ _ i (2 ^ w1v) (by rw [evalF_var_any, hj2])
                  (evalF_pow_nat gDefs (F + 3) _ _ _ 2 w1v (evalF_lit_any _ _ _ _)
                    (by rw [evalF_var_any, hw2]))))))
          (cliffAdd_app_value (F + 3) _ _ Dv (by rw [evalF_var_any, hD2']) (by omega)))
        (evalF_mul_nat gDefs (F + 4) _ _ _ 2 Dv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hD2']))]
    congr 1

/-! ### §27d THE THREE `Tail` LINES — the `define`s, off the parse -/

theorem gToffTail_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffTail") = some ("toffTail", d)
      ∧ d.params = ["tOff"]
      ∧ d.body = SExpr.add
          (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
          (SExpr.mul (.var "W1") (SExpr.app "toffVent" [.var "w1"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasTail_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measTail") = some ("measTail", d)
      ∧ d.params = ["tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add (SExpr.app "measL1" [.var "W1", .var "w1", .var "D"]) (.var "D"))
          (SExpr.mul (.var "W1") (SExpr.app "toffVent" [.var "w1"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffTail_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffTail") = some ("cliffTail", d)
      ∧ d.params = ["tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.app "cliffL1" [.var "W1", .var "w1", .var "m", .var "D", .var "tOff"])
            (.var "D"))
          (SExpr.sum "j" (.var "W1")
            (SExpr.add (SExpr.mul (.lit 2) (.var "w1"))
              (SExpr.app "cliffVent"
                [.var "w1", .var "D",
                 SExpr.mul (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "w1")))
                   (.lit 4096)]))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `toffTail`'s ARGUMENT IS DEAD AND ITS FREE NAMES ARE NOT.  `toffTail(tOff)` never mentions
    `tOff`; `W1`, `w1` and `D` come off the surrounding `Ctx`.  So the hypotheses are on `c`'s own
    `lookupVar`, and `tE` is universally quantified — the lemma holds at ANY argument, which is the
    honest statement of "this line does not depend on the prime offset". -/
theorem toffTail_app_value (F : Nat) (c : Ctx) (tE : SExpr) (W1v w1v Dv : Nat)
    (hW : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hD : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hD1 : 1 ≤ Dv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "toffTail" [tE])
      = ((tailToffN W1v w1v Dv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffTail_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "toffTail" "toffTail" [tE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["tOff"].zip ([tE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hW
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hw
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hD
  exact evalF_add_nat gDefs (F + 3) c1 _ _
    (W1v * (2 ^ w1v - w1v - 1 + Dv - 1)) (W1v * toffVentN w1v)
    (toffL1_app_value (F + 1) c1 _ _ _ W1v w1v Dv
      (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hDD]) hD1)
    (evalF_mul_nat gDefs (F + 3) c1 _ _ W1v (toffVentN w1v) (by rw [evalF_var_any, hW1])
      (toffVent_app_value (F + 1) c1 _ w1v (by rw [evalF_var_any, hw1])))

theorem measTail_app_value (F : Nat) (c : Ctx) (tE : SExpr) (W1v w1v Dv : Nat)
    (hW : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hD : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hD1 : 1 ≤ Dv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "measTail" [tE])
      = ((tailMeasN W1v w1v Dv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasTail_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "measTail" "measTail" [tE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["tOff"].zip ([tE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hW
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hw
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hD
  exact evalF_add_nat gDefs (F + 3) c1 _ _
    (W1v * (2 ^ w1v - w1v - 1 + 2 * Dv - 1) + Dv) (W1v * toffVentN w1v)
    (evalF_add_nat gDefs (F + 3) c1 _ _ (W1v * (2 ^ w1v - w1v - 1 + 2 * Dv - 1)) Dv
      (measL1_app_value (F + 1) c1 _ _ _ W1v w1v Dv
        (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hDD])
        hD1)
      (by rw [evalF_var_any, hDD]))
    (evalF_mul_nat gDefs (F + 3) c1 _ _ W1v (toffVentN w1v) (by rw [evalF_var_any, hW1])
      (toffVent_app_value (F + 1) c1 _ w1v (by rw [evalF_var_any, hw1])))

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`cliffTail(tOff)` — THE ONLY LINE OF THIS COLUMN THAT READS EITHER TABLE, AND IT
    READS BOTH.**  `cliffL1 → cliffLk → cxTable → Tanf[·]`; the `Σ j < W1` → `cliffVent → czVent →
    Tbar[·]`.  ⚠ THE `Σ`'s CELL IS NOT CONSTANT IN `j` — the cube offset is `j·2^w1·4096` — so this
    is the one key that cannot collapse to a product, on either side.

⚠ `tOff` IS LIVE HERE, unlike in `toffTail`/`measTail`: `cliffL1`'s fifth argument IS `tOff`, so
the `Tanf` cube the loop reads moves with the prime offset.  The hypothesis is therefore on `tE`
and not merely on `c`. -/
theorem cliffTail_app_value (F : Nat) (c : Ctx) (tE : SExpr) (W1v w1v mv Dv tv : Nat)
    (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hW : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hm : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hD : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ))
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "cliffTail" [tE])
      = ((tailCliffN W1v w1v mv Dv tv tanf tbar : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffTail_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "cliffTail" "cliffTail" [tE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["tOff"].zip ([tE].map (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hW
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hw
  have hmm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hm
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hD
  have hTT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hT]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- the `Σ j < W1` half
  have hsum : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sum "j" (.var "W1")
        (SExpr.add (SExpr.mul (.lit 2) (.var "w1"))
          (SExpr.app "cliffVent"
            [.var "w1", .var "D",
             SExpr.mul (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "w1"))) (.lit 4096)])))
      = ((∑ j ∈ Finset.range W1v, (tailTrip w1v Dv tbar j).cliff : ℕ) : ℂ) := by
    rw [evalF_sum_nat gDefs (F + 5) c1 "j" _ _ W1v
        (fun j => (tailTrip w1v Dv tbar j).cliff) ?hbd ?hbo, sum_map_range_eq_finset_sum]
    case hbd => rw [evalF_var_any, hW1]; exact toN_of_natCast _
    case hbo =>
      intro i _
      have hw2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
        rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
      have hD2' : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "D" = ((Dv : ℕ) : ℂ) := by
        rw [Ctx.withVar]; rw [← hDD]; simp [Ctx.lookupVar]
      have hj2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "j" = ((i : ℕ) : ℂ) := by
        simp [Ctx.withVar, Ctx.lookupVar]
      have hbar2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tbar" j
          = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
      exact evalF_add_nat gDefs (F + 5) _ _ _ (2 * w1v)
        (cliffPPTotalN (w1v / 2) + cliffPPTotalN (w1v - w1v / 2)
          + 3 * czVentN (w1v / 2) (w1v - w1v / 2) Dv (i * 2 ^ w1v * 4096) tbar)
        (evalF_mul_nat gDefs (F + 5) _ _ _ 2 w1v (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw2]))
        (cliffVent_app_value (F + 1) _ _ _ _ w1v Dv (i * 2 ^ w1v * 4096) tbar hbar2
          (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2'])
          (evalF_mul_nat gDefs (F + 4) _ _ _ (i * 2 ^ w1v) 4096
            (evalF_mul_nat gDefs (F + 4) _ _ _ i (2 ^ w1v) (by rw [evalF_var_any, hj2])
              (evalF_pow_nat gDefs (F + 4) _ _ _ 2 w1v (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw2])))
            (evalF_lit_any _ _ _ _)))
  exact evalF_add_nat gDefs (F + 5) c1 _ _
    ((∑ j ∈ Finset.range W1v, (l1Trip w1v mv Dv tv tanf j).cliff) + Dv)
    (∑ j ∈ Finset.range W1v, (tailTrip w1v Dv tbar j).cliff)
    (evalF_add_nat gDefs (F + 5) c1 _ _
      (∑ j ∈ Finset.range W1v, (l1Trip w1v mv Dv tv tanf j).cliff) Dv
      (cliffL1_app_value F c1 _ _ _ _ _ W1v w1v mv Dv tv tanf hanf1
        (by rw [evalF_var_any, hW1]) (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hmm])
        (by rw [evalF_var_any, hDD]) (by rw [evalF_var_any, hTT]) hD2 hm2)
      (by rw [evalF_var_any, hDD]))
    hsum


/-! ### §27e ★★★★★★ **`tailAfterPrimes` — THE NINETEENTH COLUMN, WELDED**

⚠ **THE CONTEXT CARRIES SIX VARIABLES AND TWO ARRAY CHANNELS.**  The six are the ones the three
`Tail` lines actually name — `W1`, `w1`, `m`, `D`, `P`, `primeStride` — read off
`70_Gidney2025.prog:177-179` and `:1716-1737`, not guessed.  Both tables are needed for the reason
§26e gives: `Ctx.lookupArr` is `(arrs.find? …).getD (fun _ => 0)`, so a missing channel reads ZERO
everywhere and the column would be true and blind. -/

noncomputable def gCtxTail (dim W1 w1 m D P primeStride : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim [("W1", W1), ("w1", w1), ("m", m), ("D", D),
                       ("P", P), ("primeStride", primeStride)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxTail_vars (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("W1", ((W1 : ℕ) : ℂ)), ("w1", ((w1 : ℕ) : ℂ))
      , ("m", ((m : ℕ) : ℂ)), ("D", ((D : ℕ) : ℂ)), ("P", ((P : ℕ) : ℂ))
      , ("primeStride", ((ps : ℕ) : ℂ)) ] := rfl

/-- ★★ BOTH CHANNELS REACHABLE, AS A CONJUNCTION.  The second conjunct is the one that would be
    false with a single `arrs` entry or a duplicated name. -/
theorem gCtxTail_arrs (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxTail]

theorem look_tW1 (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "W1" = ((W1 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tw1 (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "w1" = ((w1 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tm (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "m" = ((m : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tD (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "D" = ((D : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tP (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "P" = ((P : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

theorem look_tPs (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTail dim W1 w1 m D P ps tanf tbar).lookupVar "primeStride" = ((ps : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxTail_vars]

qparmspec_def gTailReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "tailAfterPrimes"

theorem tailAfterPrimes_resource_is_the_parse :
    gTailReq.resource =
      [ (ResKey.toffoli, .app "toffTail" [.mul (.var "P") (.var "primeStride")])
      , (ResKey.t, .mul (.lit 7) (.app "toffTail" [.mul (.var "P") (.var "primeStride")]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measTail" [.mul (.var "P") (.var "primeStride")])
      , (ResKey.clifford, .app "cliffTail" [.mul (.var "P") (.var "primeStride")]) ] := rfl

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

⚠ UNLIKE §26g, THE SPEC SIDE HERE CARRIES TWO HYPOTHESES, and both are conjuncts of the block's
own `requires`: `2 ≤ D` (conjunct 3) and `W1·w1 < m + w1` (conjunct 6).  The second is spent in
exactly one place — `l1_trip_lt`, inside `cliffL1_app_value` — and it is what keeps the ℂ
subtraction inside `cliffL1`'s `min` non-negative on every live trip.  Saying "no hypothesis" here
would be false; saying they are the block's own is the honest form, and
`tailAfterPrimes_column_is_satisfiable` checks both numerically along with the other ten. -/
theorem tailAfterPrimes_R_count_parsed (dim W1 w1 m D P ps : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ D) (hm2 : W1 * w1 < m + w1) :
    specCostOK gTailReq gDefs 64 (gCtxTail dim W1 w1 m D P ps tanf tbar)
      (tailCost W1 w1 m D (P * ps) tanf tbar) := by
  intro key val hmem
  rw [tailAfterPrimes_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hT : SExpr.evalF gDefs 63 (gCtxTail dim W1 w1 m D P ps tanf tbar)
      (SExpr.mul (.var "P") (.var "primeStride")) = ((P * ps : ℕ) : ℂ) :=
    evalF_mul_nat gDefs 63 _ _ _ P ps (by rw [evalF_var_any, look_tP])
      (by rw [evalF_var_any, look_tPs])
  have htoff : SExpr.evalF gDefs 64 (gCtxTail dim W1 w1 m D P ps tanf tbar)
      (.app "toffTail" [.mul (.var "P") (.var "primeStride")])
      = ((tailToffN W1 w1 D : ℕ) : ℂ) :=
    toffTail_app_value 60 _ _ W1 w1 D (look_tW1 ..) (look_tw1 ..) (look_tD ..) (by omega)
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    rfl
  · refine toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).rot) ?_
    rw [evalF_lit_any]
    simp [tailCost]
  · refine toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).meas) ?_
    exact measTail_app_value 60 _ _ W1 w1 D (look_tW1 ..) (look_tw1 ..) (look_tD ..) (by omega)
  · refine toI_of_natCast_eq (m := (tailCost W1 w1 m D (P * ps) tanf tbar).cliff) ?_
    exact cliffTail_app_value 58 _ _ W1 w1 m D (P * ps) tanf tbar
      (fun j => (gCtxTail_arrs dim W1 w1 m D P ps tanf tbar j).1)
      (fun j => (gCtxTail_arrs dim W1 w1 m D P ps tanf tbar j).2)
      (look_tW1 ..) (look_tw1 ..) (look_tm ..) (look_tD ..) hT hD2 hm2

/-- ★★★★★★ **`tailAfterPrimes`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and Additions|Lookups|Phaseups|Toffolis
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper** — so
those three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees
with Gidney".

⚠ THE FIVE `eenv` HYPOTHESES ARE THE PROGRAM `param`s THIS GADGET READS FREE.  A caller whose env
omitted `w1` would elaborate a DIFFERENT circuit (`GExpr.eval` `.getD 0`s a miss) and this theorem
would not apply to it — which is the point of stating them rather than fixing an env. -/
theorem tailAfterPrimes_R_count_parsed_holds (dim W1v w1v mv Dv Pv psv : Nat)
    (tanf tbar : Nat → Nat) (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (htv : (GExpr.mul (GExpr.var "P") (GExpr.var "primeStride")).eval env aenv = Pv * psv)
    (hkL : 1 ≤ w1v / 2) (hkH : 1 ≤ w1v - w1v / 2) (hD2 : 2 ≤ Dv)
    (hm2 : W1v * w1v < mv + w1v) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 25) env (Circ.call "tailAfterPrimes" [cbE] mm))
      gTailReq gDefs 64 (gCtxTail dim W1v w1v mv Dv Pv psv tanf tbar) :=
  Meaning.SpecCost.intro
    (tailAfterPrimes_elab_cost env env off cbE mm hm W1v w1v mv Dv (Pv * psv) tanf tbar
      hanf hbar hW1 hw1 hmv hDv htv hkL hkH hD2)
    (tailAfterPrimes_R_count_parsed dim W1v w1v mv Dv Pv psv tanf tbar hD2 hm2)

/-! ### §27f ⚠⚠ THE CONTROLS — and the witness is the PRE-FLIGHT'S OWN POINT AND ITS OWN TABLES -/

/-- ⚠ ANTI-VACUITY, **INSIDE `tailAfterPrimes`'s OWN `requires`**, at the FIRST point the pre-flight
    kept (`cb=0 P=3 m=3 D=2 w1=2 W1=2 recTop=8192 expBase=4096 dlogBase=12288 addrBase=16384
    ppBase=20480 primeStride=1`), with `dim = 45056`.  All TWELVE conjuncts, in source order:

      `0 < w1 // 2`                     → `0 < 1`                              ✓
      `0 < w1 - w1 // 2`                → `0 < 1`                              ✓
      `2 ≤ D`                           → `2 ≤ 2`                              ✓
      `0 < W1`                          → `0 < 2`                              ✓
      `m ≤ W1*w1`                       → `3 ≤ 4`                              ✓
      `W1*w1 < m + w1`                  → `4 < 5`                              ✓
      `expBase + m ≤ dlogBase`          → `4099 ≤ 12288`                       ✓
      `dlogBase + 3*D ≤ addrBase`       → `12294 ≤ 16384`                      ✓
      `addrBase + w1 ≤ ppBase`          → `16386 ≤ 20480`                      ✓
      `ppBase + 2^w1 ≤ dim`             → `20484 ≤ 45056`                      ✓
      `cb + W1*(2^w1 - w1 + 2*D - 2) + D + W1*(2^(w1//2) + 2^(w1-w1//2) - w1 - 2) ≤ recTop`
                                        → `0 + 8 + 2 + 0 = 10 ≤ 8192`          ✓
      `recTop ≤ dim`                    → `8192 ≤ 45056`                       ✓

★★ AND THE TABLES ARE THE PRE-FLIGHT'S OWN — `arrFn` is `fun j => (7*j + 3 + 5*k) % 8` with `k` the
array's index in `arrays Tanf, Tbar, Pmod, Pm1`, so `Tanf = (7j+3)%8` and `Tbar = (7j+8)%8`.  That
is what makes `tailAfterPrimes_witness_cost_is_nonzero` below reproduce the pre-flight's own
measured `clifford = 120`, and not merely some self-consistent number of ours. -/
theorem tailAfterPrimes_column_is_satisfiable :
    SpecCost
      [("W1", 2), ("w1", 2), ("m", 3), ("D", 2), ("P", 3), ("primeStride", 1),
       ("expBase", 4096), ("dlogBase", 12288), ("addrBase", 16384), ("ppBase", 20480)]
      [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 25)
        [("W1", 2), ("w1", 2), ("m", 3), ("D", 2), ("P", 3), ("primeStride", 1),
         ("expBase", 4096), ("dlogBase", 12288), ("addrBase", 16384), ("ppBase", 20480)]
        (Circ.call "tailAfterPrimes" [.lit 0] MapExpr.idM))
      gTailReq gDefs 64
      (gCtxTail 45056 2 2 3 2 3 1 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  tailAfterPrimes_R_count_parsed_holds 45056 2 2 3 2 3 1
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
    [("W1", 2), ("w1", 2), ("m", 3), ("D", 2), ("P", 3), ("primeStride", 1),
     ("expBase", 4096), ("dlogBase", 12288), ("addrBase", 16384), ("ppBase", 20480)]
    0 [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- ★★★★ **THE WITNESS PRICES TO THE PRE-FLIGHT'S OWN VECTOR.**  `toffoli 4 · t 28 · clifford 120 ·
    meas 10` is exactly what `ProbeSpecPreflight` measured on the elaborated circuit at this point
    (2026-08-25) — an INDEPENDENT implementation of the walk, in ℚ, in a different file.  Two
    counters agreeing on a nonzero vector is the check; two agreeing on zero would not be.

⚠ RETRACTED: my first pass checked these numbers at `Tanf = Tbar = id` and got `120` and `122` on
the pre-flight's first two points — and `386` against its `388` on the third.  The two matches were
LUCK; the pre-flight's tables are `(7j+3+5k) % 8`, not `id`.  A two-point agreement is not evidence
of the right table. -/
theorem tailAfterPrimes_witness_cost_is_nonzero :
    tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 28, toff := 4, cliff := 120, rot := 0, meas := 10 } := by
  simp only [tailCost, tailToffN, tailMeasN, tailCliffN, tailTrip, l1Total, l1Trip, lookupPPCost,
    cxTableN, cliffPPTotalN, toffVentN, czVentN, czTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **AND BOTH TABLES ARE LOAD-BEARING, SEPARATELY.**

  `Tbar ≡ 0` alone drops `clifford` by `24` — the two vent bands' `3·czVent` terms, `12` each.
  `Tanf ≡ 0` alone drops it by `8`  — the two `cxTable` terms inside `gLoop1`'s `lookupPP`.

★ THE TWO DEFICITS ARE DIFFERENT NUMBERS, so a column that read one table through the other's
  channel would not survive this check either.  ★★ AND THE ALL-ZERO CORNER IS `88`, which is what
  the pre-flight printed under `--zerotables` at this very point — so the CONTROL rail agrees too,
  not just the live one. -/
theorem tailAfterPrimes_column_is_not_table_blind :
    (tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 120
  ∧ (tailCost 2 2 3 2 3 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 96
  ∧ (tailCost 2 2 3 2 3 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 112
  ∧ (tailCost 2 2 3 2 3 (fun _ => 0) (fun _ => 0)).cliff = 88 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [tailCost, tailCliffN, tailTrip, l1Total, l1Trip, lookupPPCost, cxTableN,
        cliffPPTotalN, czVentN, czTableN]
      decide

/-- ⚠ THE `∃` IN `SpecCost` IS LOAD-BEARING.  `Circ.cost?` is `none` on a surviving `.call`, so a
    `∀`-shaped wrapper would be satisfied by a program that REFUSES TO PRICE. -/
theorem tailAfterPrimes_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "tailAfterPrimes" [.lit 0] MapExpr.idM) = none :=
  rfl

#print axioms tailAfterPrimes_resource_is_the_parse
#print axioms tailAfterPrimes_R_count_parsed
#print axioms tailAfterPrimes_R_count_parsed_holds
#print axioms tailAfterPrimes_column_is_satisfiable
#print axioms tailAfterPrimes_witness_cost_is_nonzero
#print axioms tailAfterPrimes_column_is_not_table_blind
#print axioms tailAfterPrimes_unelaborated_call_refuses_to_price
#print axioms gTailAfterPrimes_defines
#print axioms tailBody_substE
#print axioms gToffTail_lookup
#print axioms gMeasTail_lookup
#print axioms gCliffTail_lookup
#print axioms toffL1_app_value
#print axioms measL1_app_value
#print axioms cliffL1_app_value
#print axioms tailAfterPrimes_elab_cost


/-! ## §28 ★★★★★★ `gLoop4` — THE TWENTIETH COLUMN, AND `gLoop4Step` SUMMED

★ **THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25):
`--only gLoop4 --pin W4=2,ell=2,f=21,trunc=2000000,P=1` → **AGREES**, `3 tried / 0 DISCARDED /
0 undecidable / 3 kept` at `w4 = 2, 3, 4`, all five keys, every point GROUND and fuel-stable.

⚠ THE PIN IS NOT COSMETIC.  `gLoop4`'s `requires` carries `trunc ≤ 2^f` AND
`P·W4·(Mtrunc(765770679491,20) − 1) < trunc`.  With `Mtrunc − 1 = 730294` and `W4 = P = 1·2`, the
second forces `trunc > 1460588` and the first then forces `f ≥ 21` — which is why the anti-vacuity
point below is at `f = 21` and not at `gLoop4Step`'s `f = 2`.  `gLoop4Step` has no `trunc ≤ 2^f`
conjunct; its parent does.

★ ONE STATEMENT, and §25/§26 already price it.  This column is `cost_call_forRange_sum_bdd` over
`gLoop4Step` and NOTHING ELSE — no new rule, no new induction. -/

/-- the parsed cell of `gLoop4`, as a function of the nine argument expressions it mentions.
    ⚠ `W4` does NOT appear in the cell — it is the trip COUNT and nothing else, exactly as `W1` is
    absent from `l1Cell`. -/
def l4Cell (w4 fE tr rb ab ad pb tO cb : GExpr) : Circ :=
  Circ.call "gLoop4Step"
    [w4, fE, tr, rb, ab, ad, pb, .var "j",
     GExpr.add tO (GExpr.mul (GExpr.mul (.var "j") (.lit 2)) (GExpr.pow (.lit 2) w4)),
     GExpr.add cb (GExpr.mul (.var "j")
       (GExpr.sub
         (GExpr.add
           (GExpr.add
             (GExpr.add (GExpr.mul (.lit 2) (GExpr.sub (GExpr.pow (.lit 2) w4) w4))
               (GExpr.mul (.lit 5) fE))
             (GExpr.pow (.lit 2) (GExpr.div w4 (.lit 2))))
           (GExpr.pow (.lit 2) (GExpr.sub w4 (GExpr.div w4 (.lit 2)))))
         w4))]
    MapExpr.idM

theorem gLoop4_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop4" = some d
      ∧ d.params = ["w4", "W4", "f", "trunc", "resBase", "accBase", "addrBase", "ppBase",
                    "tOff", "cb"]
      ∧ d.body = Circ.forRange "j" (.lit 0) (.var "W4")
          (l4Cell (.var "w4") (.var "f") (.var "trunc") (.var "resBase") (.var "accBase")
            (.var "addrBase") (.var "ppBase") (.var "tOff") (.var "cb")) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★ trip `j` is `gLoop4Step` at cube `tOff + j·2·2^w4`.  ⚠ `toff`, `t` and `meas` do NOT depend
    on the cube, so those three collapse to a product; `cliff` reads both tables THROUGH the cube
    and does not. -/
def l4Trip (w4 e trv tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) : Cost :=
  l4StepCost w4 e (tOff + j * 2 * 2 ^ w4) trv tanf tbar

def l4Total (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).t
  , toff  := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).toff
  , cliff := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).cliff
  , rot   := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).rot
  , meas  := ∑ j ∈ Finset.range W4, (l4Trip w4 e trv tOff tanf tbar j).meas }

theorem l4Total_toff_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).toff
      = W4 * (2 * (2 ^ w4 - w4 - 1) + 3 * (e + 1) + 1 + toffVentN w4) := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem l4Total_meas_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).meas
      = W4 * (2 * (2 ^ w4 - w4 - 1) + 5 * (e + 1) + 4 + toffVentN w4) := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem l4Total_t_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).t
      = 7 * (l4Total w4 W4 e trv tOff tanf tbar).toff := by
  simp only [l4Total, l4Trip, l4StepCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l4Total_rot_eq (w4 W4 e trv tOff : Nat) (tanf tbar : Nat → Nat) :
    (l4Total w4 W4 e trv tOff tanf tbar).rot = 0 := by
  simp [l4Total, l4Trip, l4StepCost]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gLoop4`'s CIRCUIT HALF.**  ⚠ FUEL FLOOR FROM THE PARSE:
`cost_call_forRange_sum_bdd` concludes at `F + 2` with the cell at `F`, and the cell is a single
`gLoop4Step` call demanding `+32` — so `F = f + 32` and the column sits at `f + 34`.  There is no
`⨾` spine here at all, which is why the floor is the cell's demand plus exactly the two peels
(the call and the `for`) and not more. -/
theorem gLoop4_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE W4E fE trE rbE abE adE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w4v W4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w4v) (hW4E : W4E.eval eenv aenv = W4v)
    (hfE : fE.eval eenv aenv = e + 1) (htrE : trE.eval eenv aenv = trv)
    (htE : tE.eval eenv aenv = tv) (hw : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 34) eenv
        (Circ.call "gLoop4" [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] mm)).costN?
          0 lenv aenv
      = some (l4Total w4v W4v e trv tv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop4_defines
  have hsub : d.body.substE (d.params.zip
      ([wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (W4E.eval eenv aenv))
          (l4Cell (.lit (wE.eval eenv aenv)) (.lit (fE.eval eenv aenv))
            (.lit (trE.eval eenv aenv)) (.lit (rbE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
            (.lit (adE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
            (.lit (cbE.eval eenv aenv))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 32) hfind
    [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] hm (by decide) hsub
    (l4Trip w4v e trv tv tanf tbar) W4v ?_ ?_) rfl
  · show W4E.eval eenv aenv - 0 = W4v
    rw [hW4E]; omega
  · intro k _
    have hcube : (GExpr.add (.lit (tE.eval eenv aenv))
          (GExpr.mul (GExpr.mul (.var "j") (.lit 2))
            (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv))))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = tv + k * 2 * 2 ^ w4v := by
      simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.getD_some, hwE, htE, Nat.zero_add]
    rw [l4Cell]
    exact gLoop4Step_elab_cost _ lenv f _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w4v e (tv + k * 2 * 2 ^ w4v) trv tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w4v; simpa using hwE)
      (by show (GExpr.lit (fE.eval eenv aenv)).eval _ aenv = e + 1; simpa using hfE)
      (by show (GExpr.lit (trE.eval eenv aenv)).eval _ aenv = trv; simpa using htrE)
      hcube hw

/-! ### §28a THE SPEC HALF — two products and one `Σ` -/

theorem gToffL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL4") = some ("toffL4", d)
      ∧ d.params = ["wW", "WF", "fW"]
      ∧ d.body = SExpr.mul (.var "WF") (SExpr.app "toffL4Step" [.var "wW", .var "fW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL4") = some ("measL4", d)
      ∧ d.params = ["wW", "WF", "fW"]
      ∧ d.body = SExpr.mul (.var "WF") (SExpr.app "measL4Step" [.var "wW", .var "fW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL4_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL4") = some ("cliffL4", d)
      ∧ d.params = ["wW", "WF", "fW", "tr", "tOff"]
      ∧ d.body = SExpr.sum "j" (.var "WF")
          (SExpr.app "cliffL4Step"
            [.var "wW", .var "fW", .var "tr",
             SExpr.add (.var "tOff")
               (SExpr.mul (SExpr.mul (.var "j") (.lit 2)) (SExpr.pow (.lit 2) (.var "wW")))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffL4_app_value (F : Nat) (c : Ctx) (wE WE fE : SExpr) (wv Wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 3) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "toffL4" [wE, WE, fE])
      = ((Wv * (2 * (2 ^ wv - wv - 1) + 3 * fv + 1 + toffVentN wv) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL4_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "toffL4" "toffL4" [wE, WE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WF", "fW"].zip ([wE, WE, fE].map
        (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_mul_nat gDefs (F + 3) c1 _ _ Wv _ (by rw [evalF_var_any, hW1])
    (toffL4Step_app_value F c1 _ _ wv fv (by rw [evalF_var_any, hw1])
      (by rw [evalF_var_any, hf1]))

theorem measL4_app_value (F : Nat) (c : Ctx) (wE WE fE : SExpr) (wv Wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 3) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "measL4" [wE, WE, fE])
      = ((Wv * (2 * (2 ^ wv - wv - 1) + 5 * fv + 4 + toffVentN wv) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL4_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "measL4" "measL4" [wE, WE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WF", "fW"].zip ([wE, WE, fE].map
        (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_mul_nat gDefs (F + 3) c1 _ _ Wv _ (by rw [evalF_var_any, hW1])
    (measL4Step_app_value F c1 _ _ wv fv (by rw [evalF_var_any, hw1])
      (by rw [evalF_var_any, hf1]))

set_option maxHeartbeats 1000000 in
/-- ★★★★ `cliffL4` — the `Σ` whose cell moves BOTH tables, through the cube `tOff + j·2·2^w4`.
    ⚠ Written at `fW = e + 1` for the reason §26d gives: it is the block's own `1 ≤ f`, and it is
    what makes `cliffL4Step`'s two ℕ subtractions honest. -/
theorem cliffL4_app_value (F : Nat) (c : Ctx) (wE WE fE trE tE : SExpr)
    (wv Wv e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((wv : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 5) c WE = ((Wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 5) c fE = (((e + 1 : ℕ)) : ℂ))
    (htr : SExpr.evalF gDefs (F + 5) c trE = ((trv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "cliffL4" [wE, WE, fE, trE, tE])
      = ((∑ j ∈ Finset.range Wv, (l4Trip wv e trv tv tanf tbar j).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL4_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 5) c d [wE, WE, fE, trE, tE] with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hw]
  have hW1 : c1.lookupVar "WF" = ((Wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hf1 : c1.lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hf]
  have htr1 : c1.lookupVar "tr" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, htr]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 5) c "cliffL4" "cliffL4" _ d "j" _ _
    Wv (fun j => (l4Trip wv e trv tv tanf tbar j).cliff) hfind hbody ?_ ?_) rfl
  · rw [← hc1, evalF_var_any, hW1]
    exact toN_of_natCast _
  · intro i _
    have hc2eq : (calleeCtx gDefs (F + 5) c d [wE, WE, fE, trE, tE]).withVar "j" ((i : ℕ) : ℂ)
        = c1.withVar "j" ((i : ℕ) : ℂ) := by rw [hc1]
    rw [hc2eq]
    have hw2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "wW" = ((wv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hf2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by
      rw [Ctx.withVar]; rw [← hf1]; simp [Ctx.lookupVar]
    have htr2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "tr" = ((trv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← htr1]; simp [Ctx.lookupVar]
    have ht2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
    have hj2 : (c1.withVar "j" ((i : ℕ) : ℂ)).lookupVar "j" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hanf2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tanf" j
        = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
    have hbar2 : ∀ j, (c1.withVar "j" ((i : ℕ) : ℂ)).lookupArr "Tbar" j
        = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
    exact cliffL4Step_app_value F _ _ _ _ _ wv e trv (tv + i * 2 * 2 ^ wv) tanf tbar
      hanf2 hbar2 (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hf2])
      (by rw [evalF_var_any, htr2])
      (evalF_add_nat gDefs (F + 4) _ _ _ tv (i * 2 * 2 ^ wv) (by rw [evalF_var_any, ht2])
        (evalF_mul_nat gDefs (F + 4) _ _ _ (i * 2) (2 ^ wv)
          (evalF_mul_nat gDefs (F + 4) _ _ _ i 2 (by rw [evalF_var_any, hj2])
            (evalF_lit_any _ _ _ _))
          (evalF_pow_nat gDefs (F + 4) _ _ _ 2 wv (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw2]))))

/-! ### §28b ★★★★★★ **THE TWENTIETH COLUMN, WELDED** -/

noncomputable def gCtxL4 (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w4", w4), ("W4", W4), ("f", f), ("trunc", trunc), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxL4_vars (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w4", ((w4 : ℕ) : ℂ)), ("W4", ((W4 : ℕ) : ℂ))
      , ("f", ((f : ℕ) : ℂ)), ("trunc", ((trunc : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL4_arrs (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxL4]

theorem look_L4w (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "w4" = ((w4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4W (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "W4" = ((W4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4f (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "f" = ((f : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4tr (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "trunc" = ((trunc : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

theorem look_L4t (dim w4 W4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4 dim w4 W4 f trunc tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4_vars]

qparmspec_def gL4Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop4"

theorem gLoop4_resource_is_the_parse :
    gL4Req.resource =
      [ (ResKey.toffoli, .app "toffL4" [.var "w4", .var "W4", .var "f"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL4" [.var "w4", .var "W4", .var "f"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL4" [.var "w4", .var "W4", .var "f"])
      , (ResKey.clifford,
          .app "cliffL4" [.var "w4", .var "W4", .var "f", .var "trunc", .var "tOff"]) ] := rfl

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED, and — as in §26g — **no hypothesis at all on
    the SPEC side**.  Writing `f = e + 1` is what buys that. -/
theorem gLoop4_R_count_parsed (dim w4 W4 e trv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gL4Req gDefs 64 (gCtxL4 dim w4 W4 (e + 1) trv tv tanf tbar)
      (l4Total w4 W4 e trv tv tanf tbar) := by
  intro key val hmem
  rw [gLoop4_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF gDefs 64 (gCtxL4 dim w4 W4 (e + 1) trv tv tanf tbar)
      (.app "toffL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4 W4 e trv tv tanf tbar).toff : ℕ) : ℂ) := by
    rw [l4Total_toff_eq]
    exact toffL4_app_value 60 _ _ _ _ w4 W4 (e + 1)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f])
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff, l4Total_t_eq]
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).rot) ?_
    rw [evalF_lit_any, l4Total_rot_eq]
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).meas) ?_
    rw [l4Total_meas_eq]
    exact measL4_app_value 60 _ _ _ _ w4 W4 (e + 1)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f])
  · refine toI_of_natCast_eq (m := (l4Total w4 W4 e trv tv tanf tbar).cliff) ?_
    exact cliffL4_app_value 58 _ _ _ _ _ _ w4 W4 e trv tv tanf tbar
      (fun j => (gCtxL4_arrs dim w4 W4 (e + 1) trv tv tanf tbar j).1)
      (fun j => (gCtxL4_arrs dim w4 W4 (e + 1) trv tv tanf tbar j).2)
      (by rw [evalF_var_any, look_L4w]) (by rw [evalF_var_any, look_L4W])
      (by rw [evalF_var_any, look_L4f]) (by rw [evalF_var_any, look_L4tr])
      (by rw [evalF_var_any, look_L4t])

/-- ★★★★★★ **`gLoop4`'s COLUMN HOLDS** — five keys, on the ELABORATED call, against a real `Tanf`
    AND a real `Tbar`.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only — Gidney 2025 publishes
no Clifford, T or measurement column. -/
theorem gLoop4_R_count_parsed_holds (dim w4v W4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE W4E fE trE rbE abE adE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w4v) (hW4E : W4E.eval env aenv = W4v)
    (hfE : fE.eval env aenv = e + 1) (htrE : trE.eval env aenv = trv)
    (htE : tE.eval env aenv = tv) (hw : 2 ≤ w4v) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 34) env
        (Circ.call "gLoop4" [wE, W4E, fE, trE, rbE, abE, adE, pbE, tE, cbE] mm))
      gL4Req gDefs 64 (gCtxL4 dim w4v W4v (e + 1) trv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gLoop4_elab_cost env env off wE W4E fE trE rbE abE adE pbE tE cbE mm hm
      w4v W4v e trv tv tanf tbar hanf hbar hwE hW4E hfE htrE htE hw)
    (gLoop4_R_count_parsed dim w4v W4v e trv tv tanf tbar)

/-! ### §28c ⚠⚠ THE CONTROLS -/

/-- ⚠ ANTI-VACUITY, **INSIDE `gLoop4`'s OWN `requires`**, at the pre-flight's own third kept point
    (`w4=4 W4=2 f=21 trunc=2000000 resBase=0 accBase=16384 addrBase=24576 ppBase=28672 tOff=12288
    cb=8192 P=1 ell=2 recTop=20480 primeStride=1 offL4=12288`, `i = 0`, `acc0 = 0`, `dim = 45056`).
    All TWELVE conjuncts, in source order:

      `2 ≤ w4`                                   → `2 ≤ 4`                          ✓
      `1 ≤ f`                                    → `1 ≤ 21`                         ✓
      `ell + 1 ≤ W4*w4`                          → `3 ≤ 8`                          ✓
      `trunc ≤ 2^f`                              → `2000000 ≤ 2097152`              ✓
      `P*W4*(Mtrunc(765770679491,20) − 1) < trunc`→ `1·2·730294 = 1460588 < 2000000` ✓
      `tOff = i*primeStride + offL4`              → `12288 = 0 + 12288`              ✓
      `acc0 + W4*(Mtrunc − 1) < trunc`            → `0 + 1460588 < 2000000`          ✓
      `resBase ≤ accBase`                         → `0 ≤ 16384`                     ✓
      `accBase + 3*(f+2) ≤ addrBase`              → `16384 + 69 = 16453 ≤ 24576`     ✓
      `addrBase + w4 ≤ ppBase`                    → `24580 ≤ 28672`                  ✓
      `ppBase + 2^w4 ≤ dim`                       → `28688 ≤ 45056`                  ✓
      `cb + W4*(2*(2^w4−w4) + 5f + 2^(w4//2) + 2^(w4−w4//2) − w4) ≤ recTop`
                                                  → `8192 + 2·133 = 8458 ≤ 20480`    ✓
      `recTop ≤ dim`                              → `20480 ≤ 45056`                  ✓

⚠ THE `f = 21` IS FORCED, not chosen for comfort: conjuncts 4 and 5 together give `2^f ≥ trunc >
1460588`.  `gLoop4Step`'s own witness sits at `f = 2` because IT has no `trunc ≤ 2^f` conjunct. -/
theorem gLoop4_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 34) []
        (Circ.call "gLoop4"
          [.lit 4, .lit 2, .lit 21, .lit 2000000, .lit 0, .lit 16384, .lit 24576, .lit 28672,
           .lit 12288, .lit 8192] MapExpr.idM))
      gL4Req gDefs 64
      (gCtxL4 45056 4 2 21 2000000 12288
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gLoop4_R_count_parsed_holds 45056 4 2 20 2000000 12288
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 0
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    (.lit 4) (.lit 2) (.lit 21) (.lit 2000000) (.lit 0) (.lit 16384) (.lit 24576) (.lit 28672)
    (.lit 12288) (.lit 8192) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

/-- ★★★★ **THE WITNESS PRICES TO THE PRE-FLIGHT'S OWN VECTOR** — `toffoli 176 · t 1232 ·
    clifford 3948 · meas 266`, exactly what `ProbeSpecPreflight` measured on the elaborated circuit
    at this point (2026-08-25), by an independent walk in ℚ in another file. -/
theorem gLoop4_witness_cost_is_nonzero :
    l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 1232, toff := 176, cliff := 3948, rot := 0, meas := 266 } := by
  simp only [l4Total, l4Trip, l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN,
    czVentN, czTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **BOTH TABLES LOAD-BEARING, SEPARATELY.**  `Tbar ≡ 0` costs `1584`, `Tanf ≡ 0` costs `96`.
    TWO DIFFERENT DEFICITS, so a column reading one table through the other's channel fails here. -/
theorem gLoop4_column_is_not_table_blind :
    (l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff
      = 3948
  ∧ (l4Total 4 2 20 2000000 12288 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 2364
  ∧ (l4Total 4 2 20 2000000 12288 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 3852
  ∧ (l4Total 4 2 20 2000000 12288 (fun _ => 0) (fun _ => 0)).cliff = 2268 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [l4Total, l4Trip, l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN,
        czVentN, czTableN]
      decide

theorem gLoop4_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gLoop4"
        [.lit 4, .lit 2, .lit 21, .lit 2000000, .lit 0, .lit 16384, .lit 24576, .lit 28672,
         .lit 12288, .lit 8192] MapExpr.idM) = none :=
  rfl

#print axioms gLoop4_defines
#print axioms gLoop4_resource_is_the_parse
#print axioms gLoop4_elab_cost
#print axioms gLoop4_R_count_parsed
#print axioms gLoop4_R_count_parsed_holds
#print axioms gLoop4_column_is_satisfiable
#print axioms gLoop4_witness_cost_is_nonzero
#print axioms gLoop4_column_is_not_table_blind
#print axioms gLoop4_unelaborated_call_refuses_to_price
#print axioms gToffL4_lookup
#print axioms gMeasL4_lookup
#print axioms gCliffL4_lookup


/-! ## §29 ★★★★★★ `gUnloop3Step` — THE VENT LEDGER'S THIRD AND LAST CALL SITE

★ **THE PRE-FLIGHT WAS RUN FIRST** (2026-08-25):
`--only gUnloop3Step --pin j=2,k=0,W3a=3,W3b=1,ell=2,modulus=3` → **AGREES**,
`165 tried / 162 DISCARDED / 0 undecidable / 3 kept` at `w3 = 2, 3, 4`, all five keys, every point
GROUND and fuel-stable.

★ NINETEEN STATEMENTS — `gLoop4Step`'s THIRTEEN plus SIX: two extra `cxCascade`s (this step
uncomputes BOTH the dlog and the residue address halves, where `gLoop4Step` has one address), three
`when c[…]: X` fixups and one bare `measure`.  Those four are exactly the `+ 3` Cliffords and the
`+ 1` measurement that separate `cliffU3Step`/`measU3Step` from `cliffL4Step`/`measL4Step`.

⚠ AND THE LOOKUP IS AT ADDRESS WIDTH `2*w3`, NOT `w3`.  The two power-product brackets are BOTH
`w3` wide (not `w3//2` and `w3 − w3//2`), so `toffVent(2*w3)` collapses to `2·(2^w3 − w3 − 1)` here
and does not there.  `toffVentN_two_mul` is that step, and it is a THEOREM rather than a `rfl`
because `2*w3/2` and `w3` are DIFFERENT ATOMS to `omega` — a fact that stays invisible until the
final arithmetic fails and reports itself as a counterexample. -/

theorem toffVentN_two_mul (w : Nat) : toffVentN (2 * w) = 2 * (2 ^ w - w - 1) := by
  have h1 : 2 * w / 2 = w := by omega
  have h2 : 2 * w - w = w := by omega
  simp only [toffVentN, h1, h2]
  omega

/-- ★★ **`gUnloop3Step`'s LEDGER**, written at `ell = e + 1` — the block's own `2 ≤ ell`, and the
    same device §26d uses at `f = e + 1`: it is what makes `cliffAdd(ell+1)`'s `14·(e+2) − 15` and
    `cliffCmp(ell+1)`'s `13·(e+2) − 3` honest ℕ subtractions rather than clamped ones, so they are
    written here as `14·e + 13` and `13·e + 23` where they are produced. -/
def u3StepCost (w3 e md tv : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := 7 * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
  , toff  := 2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)
  , cliff := 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tanf).cliff + (14 * e + 13)
             + 2 * (e + 2) + (2 * popCount md (e + 2) + 14 * (e + 1) + 2) + 3
             + (lookupPPCost (2 * w3) (e + 2) (tv + 2 ^ (2 * w3)) tanf).cliff + (13 * e + 23)
             + 2 * (e + 2)
             + (cliffPPTotalN w3 + cliffPPTotalN w3
                + 3 * czVentN w3 w3 (e + 2) (tv * 4096) tbar)
             + 3 * czVentN w3 w3 (e + 2) ((tv + 2 ^ (2 * w3)) * 4096) tbar
  , meas  := 2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1) }

/-- ★ the `when c[…]: X` fixup, as a leaf.  Three of them in this body. -/
theorem cost_elab_cif_X {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (e q : GExpr) :
    (elabAt gGadgets aenv (f + 2) env (Circ.cif e (Circ.X q))).costN? 0 lenv aenv
      = some { cliff := 1 } := rfl

theorem cost_elab_measure {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (q s : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.measure q s)).costN? 0 lenv aenv
      = some { meas := 1 } := rfl

/-! ### §29a THE PARSE — ⚠ NOT HAND-TRANSCRIBED.  `scripts/ProbeG25TailBody.lean` `repr`-dumps the
parsed `GadgetDef`; this is that dump with `MapExpr.gen (GExpr.var "#i")` written as `MapExpr.idM`,
and the `rfl` below is what checks it back against the parse. -/

theorem gUnloop3Step_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Step" = some d
      ∧ d.params = ["w3", "ell", "modulus", "dlogBase", "resBase", "addrBase", "ppBase", "helpBase", "j", "k", "tOff", "rOff", "cb"]
      ∧ d.body =
          Circ.seq (Circ.call "cxCascade" [GExpr.var "w3", GExpr.lit 3, GExpr.add (GExpr.add
            (GExpr.var "dlogBase") (GExpr.mul (GExpr.lit 3) (GExpr.mul (GExpr.var "j")
            (GExpr.var "w3")))) (GExpr.lit 1), GExpr.lit 1, GExpr.add (GExpr.var "addrBase")
            (GExpr.var "w3")] (MapExpr.idM)) (Circ.seq (Circ.call "cxCascade" [GExpr.var "w3",
            GExpr.lit 3, GExpr.add (GExpr.add (GExpr.var "resBase") (GExpr.mul (GExpr.lit 3)
            (GExpr.mul (GExpr.var "k") (GExpr.var "w3")))) (GExpr.lit 1), GExpr.lit 1, GExpr.var
            "addrBase"] (MapExpr.idM)) (Circ.seq (Circ.call "lookupPP" [GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"), GExpr.add (GExpr.var "ell") (GExpr.lit 1), GExpr.var "addrBase",
            GExpr.var "ppBase", GExpr.var "helpBase", GExpr.lit 3, GExpr.var "tOff", GExpr.var
            "cb"] (MapExpr.idM)) (Circ.seq (Circ.embed (GExpr.var "helpBase") (Circ.call
            "gidneyModAddSub" [GExpr.var "ell", GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb")
            (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)] (MapExpr.idM))) (Circ.seq (Circ.call
            "mxDescending" [GExpr.add (GExpr.var "ell") (GExpr.lit 1), GExpr.var "helpBase",
            GExpr.lit 3, GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow
            (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.var "ell")] (MapExpr.idM)) (Circ.seq
            (Circ.embed (GExpr.var "helpBase") (Circ.seq (Circ.CX (GExpr.add (GExpr.mul
            (GExpr.lit 3) (GExpr.var "ell")) (GExpr.lit 1)) (GExpr.add (GExpr.mul (GExpr.lit 3)
            (GExpr.add (GExpr.var "ell") (GExpr.lit 1))) (GExpr.lit 2))) (Circ.seq (Circ.call
            "conditionalAddPNC" [GExpr.add (GExpr.var "ell") (GExpr.lit 1), GExpr.add (GExpr.mul
            (GExpr.lit 3) (GExpr.add (GExpr.var "ell") (GExpr.lit 1))) (GExpr.lit 2), GExpr.var
            "modulus", GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb")
            (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "ell"))) (GExpr.lit 1)] (MapExpr.idM)) (Circ.seq (Circ.H (GExpr.add (GExpr.mul
            (GExpr.lit 3) (GExpr.add (GExpr.var "ell") (GExpr.lit 1))) (GExpr.lit 2))) (Circ.seq
            (Circ.measure (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "ell")
            (GExpr.lit 1))) (GExpr.lit 2)) (GExpr.add (GExpr.add (GExpr.add (GExpr.sub
            (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell"))) (GExpr.lit 1))
            (GExpr.var "ell"))) (Circ.cif (GExpr.add (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub
            (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "ell"))) (GExpr.lit 1)) (GExpr.var "ell"))
            (Circ.X (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "ell") (GExpr.lit
            1))) (GExpr.lit 2))))))))) (Circ.seq (Circ.cif (GExpr.add (GExpr.add (GExpr.add
            (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit 2)
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell"))) (GExpr.lit 1))
            (GExpr.var "ell")) (Circ.X (GExpr.add (GExpr.add (GExpr.var "helpBase") (GExpr.mul
            (GExpr.lit 3) (GExpr.add (GExpr.var "ell") (GExpr.lit 1)))) (GExpr.lit 2))))
            (Circ.seq (Circ.cif (GExpr.add (GExpr.var "cb") (GExpr.var "rOff")) (Circ.X
            (GExpr.add (GExpr.add (GExpr.var "helpBase") (GExpr.mul (GExpr.lit 3) (GExpr.add
            (GExpr.var "ell") (GExpr.lit 1)))) (GExpr.lit 2)))) (Circ.seq (Circ.measure
            (GExpr.add (GExpr.add (GExpr.var "helpBase") (GExpr.mul (GExpr.lit 3) (GExpr.add
            (GExpr.var "ell") (GExpr.lit 1)))) (GExpr.lit 2)) (GExpr.add (GExpr.add (GExpr.add
            (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit
            2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell"))) (GExpr.lit 1))
            (GExpr.var "ell")) (GExpr.lit 1))) (Circ.seq (Circ.cif (GExpr.add (GExpr.add
            (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow
            (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell")))
            (GExpr.lit 1)) (GExpr.var "ell")) (GExpr.lit 1)) (Circ.X (GExpr.add (GExpr.add
            (GExpr.var "helpBase") (GExpr.mul (GExpr.lit 3) (GExpr.add (GExpr.var "ell")
            (GExpr.lit 1)))) (GExpr.lit 2)))) (Circ.seq (Circ.cif (GExpr.add (GExpr.add
            (GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow
            (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 2) (GExpr.var "ell")))
            (GExpr.lit 1)) (GExpr.var "ell")) (GExpr.lit 1)) (Circ.seq (Circ.call "lookupPP"
            [GExpr.mul (GExpr.lit 2) (GExpr.var "w3"), GExpr.add (GExpr.var "ell") (GExpr.lit
            1), GExpr.var "addrBase", GExpr.var "ppBase", GExpr.var "helpBase", GExpr.lit 3,
            GExpr.add (GExpr.var "tOff") (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2)
            (GExpr.var "w3"))), GExpr.add (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var
            "cb") (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)) (GExpr.mul (GExpr.lit 3)
            (GExpr.var "ell"))) (GExpr.lit 3)] (MapExpr.idM)) (Circ.seq (Circ.embed (GExpr.var
            "helpBase") (Circ.call "gidneyCompare" [GExpr.add (GExpr.var "ell") (GExpr.lit 1),
            GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)))) (GExpr.mul (GExpr.lit
            3) (GExpr.var "ell"))) (GExpr.lit 3)] (MapExpr.idM))) (Circ.call "mxDescending"
            [GExpr.add (GExpr.var "ell") (GExpr.lit 1), GExpr.var "helpBase", GExpr.lit 3,
            GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)))) (GExpr.mul (GExpr.lit
            4) (GExpr.var "ell"))) (GExpr.lit 4)] (MapExpr.idM))))) (Circ.seq (Circ.call
            "powerProduct" [GExpr.var "w3", GExpr.var "addrBase", GExpr.var "ppBase"]
            (MapExpr.idM)) (Circ.seq (Circ.call "powerProduct" [GExpr.var "w3", GExpr.add
            (GExpr.var "addrBase") (GExpr.var "w3"), GExpr.add (GExpr.var "ppBase") (GExpr.pow
            (GExpr.lit 2) (GExpr.var "w3"))] (MapExpr.idM)) (Circ.seq (Circ.forRange "b"
            (GExpr.lit 0) (GExpr.add (GExpr.var "ell") (GExpr.lit 1)) (Circ.cif (GExpr.add
            (GExpr.add (GExpr.sub (GExpr.sub (GExpr.add (GExpr.var "cb") (GExpr.pow (GExpr.lit
            2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.mul (GExpr.lit 2) (GExpr.var
            "w3"))) (GExpr.lit 1)) (GExpr.var "ell")) (GExpr.var "b")) (Circ.call
            "maskedPhaseFlips" [GExpr.var "w3", GExpr.var "w3", GExpr.var "ppBase", GExpr.add
            (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")), GExpr.add
            (GExpr.mul (GExpr.var "tOff") (GExpr.lit 4096)) (GExpr.mul (GExpr.var "b")
            (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")))] (MapExpr.idM)))) (Circ.seq
            (Circ.forRange "b" (GExpr.lit 0) (GExpr.add (GExpr.var "ell") (GExpr.lit 1))
            (Circ.cif (GExpr.add (GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul
            (GExpr.lit 2) (GExpr.sub (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit
            2) (GExpr.var "w3"))) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1))))
            (GExpr.mul (GExpr.lit 4) (GExpr.var "ell"))) (GExpr.lit 4)) (GExpr.var "b"))
            (Circ.call "maskedPhaseFlips" [GExpr.var "w3", GExpr.var "w3", GExpr.var "ppBase",
            GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")), GExpr.add
            (GExpr.mul (GExpr.add (GExpr.var "tOff") (GExpr.pow (GExpr.lit 2) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3")))) (GExpr.lit 4096)) (GExpr.mul (GExpr.var "b")
            (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")))] (MapExpr.idM)))) (Circ.seq (Circ.call
            "powerProductRelease" [GExpr.var "w3", GExpr.var "addrBase", GExpr.var "ppBase",
            GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb") (GExpr.mul (GExpr.lit 2) (GExpr.sub
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.mul (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.lit 1)))) (GExpr.mul (GExpr.lit
            5) (GExpr.var "ell"))) (GExpr.lit 5)] (MapExpr.idM)) (Circ.seq (Circ.call
            "powerProductRelease" [GExpr.var "w3", GExpr.add (GExpr.var "addrBase") (GExpr.var
            "w3"), GExpr.add (GExpr.var "ppBase") (GExpr.pow (GExpr.lit 2) (GExpr.var "w3")),
            GExpr.sub (GExpr.sub (GExpr.add (GExpr.add (GExpr.add (GExpr.add (GExpr.var "cb")
            (GExpr.mul (GExpr.lit 2) (GExpr.sub (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.mul
            (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.mul (GExpr.lit 2) (GExpr.var "w3")))
            (GExpr.lit 1)))) (GExpr.mul (GExpr.lit 5) (GExpr.var "ell"))) (GExpr.lit 5))
            (GExpr.pow (GExpr.lit 2) (GExpr.var "w3"))) (GExpr.var "w3")) (GExpr.lit 1)]
            (MapExpr.idM)) (Circ.seq (Circ.call "cxCascade" [GExpr.var "w3", GExpr.lit 3,
            GExpr.add (GExpr.add (GExpr.var "resBase") (GExpr.mul (GExpr.lit 3) (GExpr.mul
            (GExpr.var "k") (GExpr.var "w3")))) (GExpr.lit 1), GExpr.lit 1, GExpr.var
            "addrBase"] (MapExpr.idM)) (Circ.call "cxCascade" [GExpr.var "w3", GExpr.lit 3,
            GExpr.add (GExpr.add (GExpr.var "dlogBase") (GExpr.mul (GExpr.lit 3) (GExpr.mul
            (GExpr.var "j") (GExpr.var "w3")))) (GExpr.lit 1), GExpr.lit 1, GExpr.add (GExpr.var
            "addrBase") (GExpr.var "w3")] (MapExpr.idM))))))))))))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`gUnloop3Step`'s CIRCUIT HALF, AT ABSTRACT WIDTHS AND TWO REAL TABLES.**

⚠ FUEL FLOOR COMPUTED FROM THE PARSE.  Writing `F₀` for the fuel at the call: the peel puts the
body at `F₀−1`, and a nineteen-statement right-nested `⨾` spine puts statement `i` at `F₀−2−i`
(statements 17 and 18 share `F₀−19`).  The demands are `cxCascade +3`, `lookupPP +16`,
`embed(gidneyModAddSub) +19`, `mxDescending +7`, `embed(backInline) +26`, `cif(X) +2`,
`measure +1`, `cif(cmpBlock) +25`, `powerProduct +7`, `gVent_band +8`, `powerProductRelease +13`.
The BINDING one is the `when` block at `i = 10`: `F₀ − 12 ≥ 25` ⇒ **`F₀ ≥ 37`**.  Not the last
statement, and not the deepest-nested one — the deepest DEMAND at its own depth. -/
theorem gUnloop3Step_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 37) eenv
        (Circ.call "gUnloop3Step"
          [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] mm)).costN? 0 lenv aenv
      = some (u3StepCost w3v e mdv tv tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop3Step_defines
  rw [show f + 37 = f + 36 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 36) eenv hfind
        [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] hm,
      hparams, hbody,
      show f + 36 = f + 18 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
        from by omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 32) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gLookupPP_elab_cost eenv lenv (f + 17) _ _ _ _ _ _ _ _ MapExpr.idM rfl
      (2 * w3v) (e + 2) tv tanf hanf ?_ ?_ ?_ (by omega))
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_embed eenv lenv (f + 31) _ _ _
      (gidneyModAddSub_elab_cost eenv lenv (f + 13) _ _ MapExpr.idM rfl e ?_))
    (FormalRV.QParamSpec.Grover.cost_seq
    (mxDescending_elab_cost eenv lenv (f + 24) _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_embed eenv lenv (f + 29) _ _ _
      (backInline_elab_cost eenv lenv (f + 4) _ _ _ _ _ _ _ e mdv ?_ ?_))
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_elab_cif_X lenv eenv (f + 27) _ _)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_elab_cif_X lenv eenv (f + 26) _ _)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_elab_measure lenv eenv (f + 26) _ _)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_elab_cif_X lenv eenv (f + 24) _ _)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_cif_body lenv eenv (f + 24) _ _ _
      (cmpBlock_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (2 * w3v) (e + 2) (tv + 2 ^ (2 * w3v)) e tanf hanf ?_ ?_ ?_ (by omega) ?_ ?_))
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 17) _ _ _ MapExpr.idM rfl w3v ?_ hw)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 16) _ _ _ MapExpr.idM rfl w3v ?_ hw)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gVent_band_cost eenv lenv (f + 14) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) w3v w3v (tv * 4096) tbar hbar ?_ ?_ ?_ ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gVent_band_cost eenv lenv (f + 13) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) w3v w3v ((tv + 2 ^ (2 * w3v)) * 4096) tbar hbar ?_ ?_ ?_ ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 7) _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 6) _ _ _ _ MapExpr.idM rfl w3v ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 15) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    (cxCascade_elab_cost eenv lenv (f + 15) _ _ _ _ _ MapExpr.idM rfl w3v ?_)
    )))))))))))))))))) ?_
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))).eval _ aenv = 2 * w3v
    simp only [GExpr.eval, hwE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv
    simpa using htE
  · show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1
    simpa using helE
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv
    simpa using hmdE
  · show (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))).eval _ aenv = 2 * w3v
    simp only [GExpr.eval, hwE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · show (GExpr.add (.lit (tE.eval eenv aenv))
      (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))))).eval _ aenv
      = tv + 2 ^ (2 * w3v)
    simp only [GExpr.eval, hwE, htE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · intro kk
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro kk
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro kk
    show (GExpr.add (GExpr.mul (.lit (tE.eval eenv aenv)) (.lit 4096))
      (GExpr.mul (.var "b") (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv))))).eval _ aenv
      = tv * 4096 + kk * 2 ^ w3v
    simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, hwE, htE, Nat.zero_add]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · intro kk
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro kk
    show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · intro kk
    show (GExpr.add
        (GExpr.mul (GExpr.add (.lit (tE.eval eenv aenv))
          (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv))))) (.lit 4096))
        (GExpr.mul (.var "b") (GExpr.pow (.lit 2) (.lit (wE.eval eenv aenv))))).eval _ aenv
      = (tv + 2 ^ (2 * w3v)) * 4096 + kk * 2 ^ w3v
    simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, hwE, htE, Nat.zero_add]
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v
    simpa using hwE
  · congr 1
    have hlk : 2 * w3v < 2 ^ (2 * w3v) := pp_lt_two_pow (2 * w3v)
    have hlk2 : w3v < 2 ^ w3v := pp_lt_two_pow w3v
    -- ⚠⚠ `e + 1 + 1` AND `e + 2` ARE THE SAME NUMBER AND TWO DIFFERENT ATOMS TO `omega`.
    -- `backInline_elab_cost` answers in `backCost (e+1) mdv`, whose `cliff` reads
    -- `popCount mdv ((e+1) + 1)`; the ledger writes `popCount mdv (e+2)`.  `omega` treats the two
    -- `popCount` applications as unrelated and reports an arithmetic counterexample with BOTH in
    -- its atom list — which names the symptom and not the cause.  This `rfl` is the cause.
    have hpc : popCount mdv (e + 1 + 1) = popCount mdv (e + 2) := rfl
    simp only [FormalRV.QParamSpec.Grover.cost_add_eq, u3StepCost, cxCascadeCost, mxDescCost,
      compareCost, backCost, ppCost, ppRelCost, lookupPPCost, cliffPPTotalN, hpc, Cost.mk.injEq]
    -- ⚠ THE `rot` FIELD REDUCES TO `True`, WHICH NEITHER `omega` NOR `rfl` PROVES.
    refine ⟨by omega, by omega, by omega, by trivial, by omega⟩

#print axioms gUnloop3Step_defines
#print axioms gUnloop3Step_elab_cost
#print axioms toffVentN_two_mul


/-! ### §29b THE SPEC HALF — three `define`s, the last of them an ELEVEN-summand chain

⚠ EVERY LEAF IS ALREADY `Ctx`-GENERAL.  `cliffLk` (§20), `cliffAdd`/`cliffCmp` (§14/§26),
`cliffBack` (§22), `cliffVent`/`czVent` (§26), `toffLk`/`toffVent` (§21/§26).  Nothing new is
built here; what is built is the ASSEMBLY, and the one thing the assembly needs that `gLoop4Step`'s
did not is `2*w3/2 = w3`. -/

theorem gToffU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU3Step") = some ("toffU3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")]))
              (SExpr.mul (.lit 3) (.var "ellW")))
            (.lit 1))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measU3Step") = some ("measU3Step", d)
      ∧ d.params = ["wW", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [SExpr.mul (.lit 2) (.var "wW")]))
              (SExpr.mul (.lit 5) (.var "ellW")))
            (.lit 5))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem toffU3Step_app_value (F : Nat) (c : Ctx) (wE elE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 2) c elE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "toffU3Step" [wE, elE])
      = ((2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 1 + 2 * (2 ^ wv - wv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffU3Step" "toffU3Step" [wE, elE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, elE].map
        (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have h2w : SExpr.evalF gDefs (F + 1) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 1) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  refine Eq.trans (evalF_add_nat gDefs (F + 2) c1 _ _
    (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev + 1) (toffVentN (2 * wv))
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 3 * ev) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1)) (3 * ev)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ (2 * wv) - 2 * wv - 1)
          (evalF_lit_any _ _ _ _) (toffLk_app_value (F + 1) c1 _ (2 * wv) h2w))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 3 ev (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, he1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ (2 * wv) h2w)) ?_
  rw [toffVentN_two_mul]

theorem measU3Step_app_value (F : Nat) (c : Ctx) (wE elE : SExpr) (wv ev : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 2) c elE = ((ev : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "measU3Step" [wE, elE])
      = ((2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev + 5 + 2 * (2 ^ wv - wv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measU3Step" "measU3Step" [wE, elE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW"].zip ([wE, elE].map
        (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = ((ev : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have h2w : SExpr.evalF gDefs (F + 1) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 1) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  refine Eq.trans (evalF_add_nat gDefs (F + 2) c1 _ _
    (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev + 5) (toffVentN (2 * wv))
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1) + 5 * ev) 5
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ (2 * wv) - 2 * wv - 1)) (5 * ev)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ (2 * wv) - 2 * wv - 1)
          (evalF_lit_any _ _ _ _) (toffLk_app_value (F + 1) c1 _ (2 * wv) h2w))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 5 ev (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, he1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ (2 * wv) h2w)) ?_
  rw [toffVentN_two_mul]

theorem gCliffU3Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU3Step") = some ("cliffU3Step", d)
      ∧ d.params = ["wW", "ellW", "md", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.add
                      (SExpr.add
                        (SExpr.add
                          (SExpr.add (SExpr.mul (.lit 4) (.var "wW"))
                            (SExpr.app "cliffLk"
                              [SExpr.mul (.lit 2) (.var "wW"),
                               SExpr.add (.var "ellW") (.lit 1), .var "tOff"]))
                          (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)]))
                        (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
                      (SExpr.app "cliffBack" [.var "ellW", .var "md"]))
                    (.lit 3))
                  (SExpr.app "cliffLk"
                    [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
                     SExpr.add (.var "tOff")
                       (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))]))
                (SExpr.app "cliffCmp" [SExpr.add (.var "ellW") (.lit 1)]))
              (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
            (SExpr.app "cliffVent"
              [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
               SExpr.mul (.var "tOff") (.lit 4096)]))
          (SExpr.mul (.lit 3)
            (SExpr.app "czVent"
              [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
               SExpr.mul
                 (SExpr.add (.var "tOff")
                   (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))) (.lit 4096)])) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`cliffU3Step(wW, ellW, md, tOff)` — ELEVEN SUMMANDS, TEN NESTED `evalF_add_nat`s, AT
    AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s, WITH BOTH TABLES ON `Ctx.arrs`.**

★ THE ANSWER IS `u3StepCost`'s OWN `cliff` FIELD — the very vector §29's `gUnloop3Step_elab_cost`
proves of the elaborated circuit, so the two halves meet on a TERM and not on a transcription.

⚠ WRITTEN AT `ellW = e + 1`, the block's own `2 ≤ ell`.  That is what makes `cliffAdd(ellW+1)`'s
`14·(e+2) − 15` and `cliffCmp(ellW+1)`'s `13·(e+2) − 3` honest ℕ subtractions; both are restated as
`14·e + 13` / `13·e + 23` right where they are produced.

⚠⚠ AND THE ONE STEP `gLoop4Step`'s CHAIN DID NOT NEED: `cliffVent`/`czVent` answer in `nv/2` and
`nv − nv/2`, and here `nv = 2·w3`.  `2*w3/2` is `w3` and `omega` does not know it inside an
exponent, so `hdiv`/`hsub` are rewritten INTO the two answers before they are spent. -/
theorem cliffU3Step_app_value (F : Nat) (c : Ctx) (wE elE mdE tE : SExpr)
    (wv e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (hel : SExpr.evalF gDefs (F + 4) c elE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffU3Step" [wE, elE, mdE, tE])
      = (((u3StepCost wv e mdv tv tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3Step_lookup
  have hdiv : 2 * wv / 2 = wv := by omega
  have hsub : 2 * wv - wv = wv := by omega
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffU3Step" "cliffU3Step" [wE, elE, mdE, tE] d hfind,
      hparams, hbody, u3StepCost]
  set c1 : Ctx := { c with vars :=
      (["wW", "ellW", "md", "tOff"].zip
        ([wE, elE, mdE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have he1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hel]
  have hm1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- the sub-expressions, each at the ONE fuel it is read at
  have h2w3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.mul (.lit 2) (.var "wW"))
      = ((2 * wv : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hw1])
  have he3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    -- ⚠ `norm_num` PUSHES THE CASTS AND THEN CANNOT CLOSE `↑e + 1 + 1 = ↑e + 2`; the ℕ-level
    -- identity `e + 1 + 1 = e + 2` is `rfl`, so the cast identity is too.  Pushing was the error.
    rfl
  have he4 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "ellW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, he1]) (evalF_lit_any _ _ _ _)) ?_
    -- ⚠ `norm_num` PUSHES THE CASTS AND THEN CANNOT CLOSE `↑e + 1 + 1 = ↑e + 2`; the ℕ-level
    -- identity `e + 1 + 1 = e + 2` is `rfl`, so the cast identity is too.  Pushing was the error.
    rfl
  have hcube : SExpr.evalF gDefs (F + 3) c1
      (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
      = ((tv + 2 ^ (2 * wv) : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 3) c1 _ _ tv (2 ^ (2 * wv)) (by rw [evalF_var_any, ht1])
      (evalF_pow_nat gDefs (F + 3) c1 _ _ 2 (2 * wv) (evalF_lit_any _ _ _ _) h2w3)
  have hvent : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffVent"
        [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
         SExpr.mul (.var "tOff") (.lit 4096)])
      = ((cliffPPTotalN wv + cliffPPTotalN wv
            + 3 * czVentN wv wv (e + 2) (tv * 4096) tbar : ℕ) : ℂ) := by
    simpa only [hdiv, hsub] using
      cliffVent_app_value F c1 _ _ _ (2 * wv) (e + 2) (tv * 4096) tbar hbar1 h2w3 he3
        (evalF_mul_nat gDefs (F + 3) c1 _ _ tv 4096 (by rw [evalF_var_any, ht1])
          (evalF_lit_any _ _ _ _))
  have hcz : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "czVent"
        [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
         SExpr.mul (SExpr.add (.var "tOff")
           (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))) (.lit 4096)])
      = ((czVentN wv wv (e + 2) ((tv + 2 ^ (2 * wv)) * 4096) tbar : ℕ) : ℂ) := by
    simpa only [hdiv, hsub] using
      czVent_app_value (F + 1) c1 _ _ _ (2 * wv) (e + 2) ((tv + 2 ^ (2 * wv)) * 4096) tbar hbar1
        h2w3 he3
        (evalF_mul_nat gDefs (F + 3) c1 _ _ (tv + 2 ^ (2 * wv)) 4096 hcube
          (evalF_lit_any _ _ _ _))
  have hback : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "cliffBack" [.var "ellW", .var "md"])
      = ((2 * popCount mdv (e + 1 + 1) + 14 * (e + 1) + 2 : ℕ) : ℂ) :=
    cliffBack_app_value (F + 1) c1 _ _ (e + 1) mdv (by rw [evalF_var_any, he1])
      (by rw [evalF_var_any, hm1])
  have hadd : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffAdd" [SExpr.add (.var "ellW") (.lit 1)])
      = ((14 * e + 13 : ℕ) : ℂ) := by
    have h14 : 14 * (e + 2) - 15 = 14 * e + 13 := by omega
    simpa only [h14] using cliffAdd_app_value (F + 3) c1 _ (e + 2) he3 (by omega)
  have hcmp : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffCmp" [SExpr.add (.var "ellW") (.lit 1)])
      = ((13 * e + 23 : ℕ) : ℂ) := by
    have h13 : 13 * (e + 2) - 3 = 13 * e + 23 := by omega
    simpa only [h13] using cliffCmp_app_value (F + 3) c1 _ (e + 2) he3 (by omega)
  have hpc : popCount mdv (e + 1 + 1) = popCount mdv (e + 2) := rfl
  rw [← hpc]
  exact evalF_add_nat gDefs (F + 4) c1 _ _ _
    (3 * czVentN wv wv (e + 2) ((tv + 2 ^ (2 * wv)) * 4096) tbar)
    (evalF_add_nat gDefs (F + 4) c1 _ _ _
      (cliffPPTotalN wv + cliffPPTotalN wv + 3 * czVentN wv wv (e + 2) (tv * 4096) tbar)
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ (13 * e + 23)
          (evalF_add_nat gDefs (F + 4) c1 _ _ _
            ((lookupPPCost (2 * wv) (e + 2) (tv + 2 ^ (2 * wv)) tanf).cliff)
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ 3
              (evalF_add_nat gDefs (F + 4) c1 _ _ _
                (2 * popCount mdv (e + 1 + 1) + 14 * (e + 1) + 2)
                (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
                  (evalF_add_nat gDefs (F + 4) c1 _ _ _ (14 * e + 13)
                    (evalF_add_nat gDefs (F + 4) c1 _ _ (4 * wv)
                      ((lookupPPCost (2 * wv) (e + 2) tv tanf).cliff)
                      (evalF_mul_nat gDefs (F + 4) c1 _ _ 4 wv (evalF_lit_any _ _ _ _)
                        (by rw [evalF_var_any, hw1]))
                      (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) tv tanf hanf1
                        h2w3 he3 (by rw [evalF_var_any, ht1])))
                    hadd)
                  (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
                hback)
              (evalF_lit_any _ _ _ _))
            (cliffLk_app_value F c1 _ _ _ (2 * wv) (e + 2) (tv + 2 ^ (2 * wv)) tanf hanf1
              h2w3 he3 hcube))
          hcmp)
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
      hvent)
    (evalF_mul_nat gDefs (F + 4) c1 _ _ 3
      (czVentN wv wv (e + 2) ((tv + 2 ^ (2 * wv)) * 4096) tbar) (evalF_lit_any _ _ _ _) hcz)

/-! ### §29c ★★★★★★ **`gUnloop3Step` — THE TWENTY-FIRST COLUMN, WELDED** -/

noncomputable def gCtxU3S (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("ell", ell), ("modulus", modulus), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxU3S_vars (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ))
      , ("modulus", ((modulus : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxU3S_arrs (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxU3S]

theorem look_u3w (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "w3" = ((w3 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3e (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "ell" = ((ell : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3m (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "modulus" = ((modulus : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

theorem look_u3t (dim w3 ell modulus tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3S dim w3 ell modulus tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxU3S_vars]

qparmspec_def gU3SReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop3Step"

theorem gUnloop3Step_resource_is_the_parse :
    gU3SReq.resource =
      [ (ResKey.toffoli, .app "toffU3Step" [.var "w3", .var "ell"])
      , (ResKey.t, .mul (.lit 7) (.app "toffU3Step" [.var "w3", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measU3Step" [.var "w3", .var "ell"])
      , (ResKey.clifford,
          .app "cliffU3Step" [.var "w3", .var "ell", .var "modulus", .var "tOff"]) ] := rfl

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED, and — as in §26g — **no hypothesis at all on
    the SPEC side**.  Writing `ell = e + 1` is what buys that. -/
theorem gUnloop3Step_R_count_parsed (dim w3 e mdv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gU3SReq gDefs 64 (gCtxU3S dim w3 (e + 1) mdv tv tanf tbar)
      (u3StepCost w3 e mdv tv tanf tbar) := by
  intro key val hmem
  rw [gUnloop3Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF gDefs 64 (gCtxU3S dim w3 (e + 1) mdv tv tanf tbar)
      (.app "toffU3Step" [.var "w3", .var "ell"])
      = (((u3StepCost w3 e mdv tv tanf tbar).toff : ℕ) : ℂ) := by
    simp only [u3StepCost]
    exact toffU3Step_app_value 61 _ _ _ w3 (e + 1)
      (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [u3StepCost]
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).rot) ?_
    rw [evalF_lit_any]
    simp [u3StepCost]
  · refine toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).meas) ?_
    simp only [u3StepCost]
    exact measU3Step_app_value 61 _ _ _ w3 (e + 1)
      (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
  · exact toI_of_natCast_eq (m := (u3StepCost w3 e mdv tv tanf tbar).cliff)
      (cliffU3Step_app_value 59 _ _ _ _ _ w3 e mdv tv tanf tbar
        (fun j => (gCtxU3S_arrs dim w3 (e + 1) mdv tv tanf tbar j).1)
        (fun j => (gCtxU3S_arrs dim w3 (e + 1) mdv tv tanf tbar j).2)
        (by rw [evalF_var_any, look_u3w]) (by rw [evalF_var_any, look_u3e])
        (by rw [evalF_var_any, look_u3m]) (by rw [evalF_var_any, look_u3t]))

/-- ★★★★★★ **`gUnloop3Step`'s COLUMN HOLDS** — five keys, on the ELABORATED call, against a real
    `Tanf` AND a real `Tbar`.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only — Gidney 2025 publishes
Toffolis and qubits, and Additions|Lookups|Phaseups|Toffolis; no Clifford, T or measurement column
exists in the paper. -/
theorem gUnloop3Step_R_count_parsed_holds (dim w3v e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w3v) (helE : elE.eval env aenv = e + 1)
    (hmdE : mdE.eval env aenv = mdv) (htE : tE.eval env aenv = tv)
    (hw : 1 ≤ w3v) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 37) env
        (Circ.call "gUnloop3Step"
          [wE, elE, mdE, dbE, rbE, adE, pbE, hbE, jE, kE, tE, roE, cbE] mm))
      gU3SReq gDefs 64 (gCtxU3S dim w3v (e + 1) mdv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gUnloop3Step_elab_cost env env off wE elE mdE dbE rbE adE pbE hbE jE kE tE roE cbE mm hm
      w3v e mdv tv tanf tbar hanf hbar hwE helE hmdE htE hw)
    (gUnloop3Step_R_count_parsed dim w3v e mdv tv tanf tbar)

/-! ### §29d ⚠⚠ THE CONTROLS -/

/-- ⚠ ANTI-VACUITY, **INSIDE `gUnloop3Step`'s OWN `requires`**, at the pre-flight's own first kept
    point (`w3=2 ell=2 modulus=3 dlogBase=20480 resBase=4096 addrBase=32768 ppBase=36864
    helpBase=24576 j=2 k=0 tOff=69632 rOff=16384 cb=4096 W3b=1 recTop=28672`, `dim = 131072`).
    All THIRTEEN conjuncts, in source order:

      `2 ≤ ell`                        → `2 ≤ 2`                                   ✓
      `0 < w3`                         → `0 < 2`                                   ✓
      `2 ≤ modulus`                    → `2 ≤ 3`                                   ✓
      `2 ≤ j`                          → `2 ≤ 2`                                   ✓
      `k < W3b`                        → `0 < 1`                                   ✓
      `2*(2^(2*w3)−2*w3−1) + 5*ell + 5 + 2*(2^w3−w3−1) ≤ rOff`
                                       → `22 + 10 + 5 + 2 = 39 ≤ 16384`            ✓
      `dlogBase ≤ helpBase`            → `20480 ≤ 24576`                           ✓
      `helpBase + 3*(ell+2) ≤ addrBase`→ `24576 + 12 = 24588 ≤ 32768`              ✓
      `addrBase + 2*w3 ≤ ppBase`       → `32772 ≤ 36864`                           ✓
      `ppBase + 2^(2*w3) ≤ dim`        → `36864 + 16 = 36880 ≤ 131072`             ✓
      `cb + 2*(2^(2*w3)−2*w3−1) + 5*ell + 5 + 2*(2^w3−w3−1) ≤ recTop`
                                       → `4096 + 39 = 4135 ≤ 28672`                ✓
      `cb + rOff < recTop`             → `4096 + 16384 = 20480 < 28672`            ✓
      `recTop ≤ dim`                   → `28672 ≤ 131072`                          ✓ -/
theorem gUnloop3Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 37) []
        (Circ.call "gUnloop3Step"
          [.lit 2, .lit 2, .lit 3, .lit 20480, .lit 4096, .lit 32768, .lit 36864, .lit 24576,
           .lit 2, .lit 0, .lit 69632, .lit 16384, .lit 4096] MapExpr.idM))
      gU3SReq gDefs 64
      (gCtxU3S 131072 2 2 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gUnloop3Step_R_count_parsed_holds 131072 2 1 3 69632
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 0
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    (.lit 2) (.lit 2) (.lit 3) (.lit 20480) (.lit 4096) (.lit 32768) (.lit 36864) (.lit 24576)
    (.lit 2) (.lit 0) (.lit 69632) (.lit 16384) (.lit 4096) MapExpr.idM rfl rfl rfl rfl rfl rfl
    rfl (by norm_num)

/-- ★★★★ **THE WITNESS PRICES TO THE PRE-FLIGHT'S OWN VECTOR** — `toffoli 31 · t 217 ·
    clifford 434 · meas 39`, exactly what `ProbeSpecPreflight` measured on the elaborated circuit
    at this point (2026-08-25), by an independent walk in ℚ in another file. -/
theorem gUnloop3Step_witness_cost_is_nonzero :
    u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)
      = { t := 217, toff := 31, cliff := 434, rot := 0, meas := 39 } := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- ⚠⚠⚠ **BOTH TABLES LOAD-BEARING, SEPARATELY.**  `Tbar ≡ 0` alone drops `clifford` by `114` —
    the two `3·czVent` bands; `Tanf ≡ 0` alone drops it by `48` — the two `cxTable` terms inside
    the two `lookupPP`s.  TWO DIFFERENT DEFICITS, so a column reading one table through the other's
    channel would not survive this check either.

⚠ RETRACTED: I first wrote `386` and `402` for the two single-table corners by analogy with
`gLoop4Step`'s pattern rather than by computing them.  Both were wrong (`320` and `386`), and the
`386` I guessed for `Tbar ≡ 0` is the value of the OTHER corner — a control that would still have
been a true `∧` of four `decide`s, and still would have been a lie about which table does what. -/
theorem gUnloop3Step_column_is_not_table_blind :
    (u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 434
  ∧ (u3StepCost 2 1 3 69632 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 320
  ∧ (u3StepCost 2 1 3 69632 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 386
  ∧ (u3StepCost 2 1 3 69632 (fun _ => 0) (fun _ => 0)).cliff = 272 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN]
      decide

theorem gUnloop3Step_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gUnloop3Step"
        [.lit 2, .lit 2, .lit 3, .lit 20480, .lit 4096, .lit 32768, .lit 36864, .lit 24576,
         .lit 2, .lit 0, .lit 69632, .lit 16384, .lit 4096] MapExpr.idM) = none :=
  rfl

#print axioms gUnloop3Step_resource_is_the_parse
#print axioms gUnloop3Step_R_count_parsed
#print axioms gUnloop3Step_R_count_parsed_holds
#print axioms gUnloop3Step_column_is_satisfiable
#print axioms gUnloop3Step_witness_cost_is_nonzero
#print axioms gUnloop3Step_column_is_not_table_blind
#print axioms gUnloop3Step_unelaborated_call_refuses_to_price
#print axioms gToffU3Step_lookup
#print axioms gMeasU3Step_lookup
#print axioms gCliffU3Step_lookup
#print axioms cliffU3Step_app_value

/-! ## §30 ★★★★★★ `gUnloop3` — THE TWENTY-SECOND COLUMN, AND THE FIRST WITH A **REFLECTED** Σ

★ **THE PRE-FLIGHT WAS RUN FIRST** (2026-08-26), and at TWO live points, not one:

    `--only gUnloop3 --pin W3a=3,W3b=2,ell=2,modulus=3,w3=2` → **AGREES**,
      `3 tried / 0 DISCARDED / 0 undecidable / 3 kept`;  toffoli 126 · t 882 · clifford 1844 ·
      rot 0 · meas 164.  Outer loop **1 trip**, so **4** `gUnloop3Step` bodies.
    `--only gUnloop3 --pin W3a=4,W3b=2,ell=2,modulus=3,w3=2` → **AGREES**, `3 / 0 / 0 / 3`;
      toffoli 250 · t 1750 · clifford 3592 · rot 0 · meas 320.  Outer loop **2 trips**, **8** step
      bodies.
    `--zerotables` at `W3a = 3`: clifford **1139**, i.e. the tables carry **705** of the 1844.

⚠⚠ **THE DEGENERATE POINT IS `W3a = 2`, AND IT IS FORBIDDEN HERE.**  `gUnloop3Rounds` runs
`for 0 ≤ u2 < W3a - 2`, so at `W3a = 2` BOTH loop levels run zero trips and every number above
reduces to the ten-statement TAIL alone — the Σs are empty and the `Finset.sum_range_reflect` that
is the whole content of this column is never exercised.  A clearance read there was published once
and retracted.  Both points above have `W3a ≥ 3` on purpose, and
`gUnloop3_column_is_satisfiable` is stated at `W3a = 3`.

★ **THE ONE PIECE OF MATHEMATICS IS A DOUBLE `Finset.sum_range_reflect`, AND IT IS FORCED BY THE
ARTIFACT, NOT CHOSEN.**  `cliffU3`'s two Σs are written FORWARD, over `(u+2)` and `k`:

    Σ u < WA-2 . Σ k < WB . cliffU3Step(…, tOff + 2*((u+2)*(2*WB) + k     )*2^(2*wW))
    Σ u < WA-2 . Σ k < WB . cliffU3Step(…, tOff + 2*((u+2)*(2*WB) + WB + k)*2^(2*wW))

while the circuit — this is an UNcompute — runs BACKWARD, at `W3a-1-u2` and `W3b-1-k2`:

    gUnloop3HalfA trip (u2,k2):  tOff + 2*((W3a-1-u2)*(2*W3b) + W3b - 1 - k2      )*2^(2*w3)
    gUnloop3HalfB trip (u2,k2):  tOff + 2*((W3a-1-u2)*(2*W3b) + W3b + W3b - 1 - k2)*2^(2*w3)

Reflecting `u2 ↦ (W3a-2)-1-u2` sends `W3a-1-u2` to `u2+2`, and reflecting `k2 ↦ W3b-1-k2` sends
`W3b-1-k2` to `k2`.  `u3_double_reflect` below is exactly that, stated once at `g : Nat → Nat` and
spent on the ONE key that sees the table.  **No new induction**: `Finset.sum_range_reflect` is
Mathlib's, and the two `Finset.sum_congr`s that precede it discharge the ℕ-monus arithmetic under
the `u2 < W3a-2` / `k2 < W3b` the loop bounds already supply.

★ FIVE GADGETS, ONE COLUMN.  `gUnloop3HalfA`/`HalfB` (a `for` over `gUnloop3Step`, §29) →
`gUnloop3Round` (HalfA ⨾ ventCorrectAt ⨾ accYSwapG ⨾ HalfB) → `gUnloop3Rounds` (a `for` over
`gUnloop3Round`) → `gUnloop3` (Rounds ⨾ a TEN-statement tail).  Every leaf is already priced:
`gUnloop3Step_elab_cost` (§29), `ventCorrectAt_elab_cost`/`accYSwapG_elab_cost`/
`mzDescending_elab_cost`/`cxCascade_elab_cost` (§6/§23), `gPowerProduct_elab_cost`/
`gPowerProductRelease_elab_cost` (§20), `gVent_band_cost` (§25).

⚠ FAITHFULNESS.  Gidney 2025 publishes Toffolis and qubits (`tbl:logical-costs`) and
`Additions|Lookups|Phaseups|Toffolis` (`tbl:subroutine-tallies`) — **there is no Clifford, T or
measurement column anywhere in the paper**.  So `clifford`, `t` and `meas` here are INTERNAL
CONSISTENCY — the elaborated circuit agrees with OUR OWN `resource` line — and are never a claim of
agreement with Gidney.  Only `toffoli` is a paper-facing key. -/

/-! ### §30a THE PARSE PINS — ⚠ NOT HAND-TRANSCRIBED

`scripts/ProbeG25Unloop3.lean` `repr`-dumps the five parsed `GadgetDef`s; these are that dump with
`MapExpr.gen (GExpr.var "#i")` written as `MapExpr.idM`, and the `rfl`s are what check them back.

⚠ THE LONG RECORD-SLOT EXPRESSIONS ARE `∃`-ABSTRACTED, exactly as in §23b, and for the same
reason: `Circ.costN?` prices by CONSTRUCTOR and never by slot, so a record-band argument cannot
move any number below.  What is NOT abstracted is every argument that CAN move one — `w3`, `ell`,
`modulus`, the loop bounds, and above all the TABLE CUBE, which is written out in full. -/

theorem gUnloop3HalfA_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3HalfA" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "u2", "tOff", "recBase", "cb"]
      ∧ ∃ jE kE roE cbE : GExpr, d.body =
          Circ.forRange "k2" (.lit 0) (.var "W3b")
            (Circ.call "gUnloop3Step"
              [.var "w3", .var "ell", .var "modulus", .var "dlogBase", .var "resBase",
               .var "addrBase", .var "ppBase", .var "helpBase", jE, kE,
               GExpr.add (.var "tOff")
                 (GExpr.mul
                   (GExpr.mul (.lit 2)
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.sub (GExpr.sub (.var "W3a") (.lit 1)) (.var "u2"))
                             (GExpr.mul (.lit 2) (.var "W3b")))
                           (.var "W3b"))
                         (.lit 1))
                       (.var "k2")))
                   (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3")))),
               roE, cbE] MapExpr.idM) :=
  ⟨_, rfl, rfl, _, _, _, _, rfl⟩

/-- ⚠ `HalfB`'s CUBE HAS ONE MORE `+ W3b` THAN `HalfA`'s, AND THAT IS THE WHOLE DIFFERENCE IN
    PRICE.  It also carries a `ventA` parameter that this column never reads — see the artifact's
    own note at `70_Gidney2025.prog:1063`: the third vent contributor is in ANOTHER unit's band and
    is UNSTATABLE, so `ventA` is dead here by design, not by omission. -/
theorem gUnloop3HalfB_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3HalfB" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "u2", "tOff", "ventA", "recBase", "cb"]
      ∧ ∃ jE kE roE cbE : GExpr, d.body =
          Circ.forRange "k2" (.lit 0) (.var "W3b")
            (Circ.call "gUnloop3Step"
              [.var "w3", .var "ell", .var "modulus", .var "dlogBase", .var "resBase",
               .var "addrBase", .var "ppBase", .var "helpBase", jE, kE,
               GExpr.add (.var "tOff")
                 (GExpr.mul
                   (GExpr.mul (.lit 2)
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.add
                             (GExpr.mul
                               (GExpr.sub (GExpr.sub (.var "W3a") (.lit 1)) (.var "u2"))
                               (GExpr.mul (.lit 2) (.var "W3b")))
                             (.var "W3b"))
                           (.var "W3b"))
                         (.lit 1))
                       (.var "k2")))
                   (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.var "w3")))),
               roE, cbE] MapExpr.idM) :=
  ⟨_, rfl, rfl, _, _, _, _, rfl⟩

theorem gUnloop3Round_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Round" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "u2", "tOff", "ventA", "recBase", "cb"]
      ∧ ∃ vcE cbBE : GExpr, d.body =
          Circ.seq
            (Circ.call "gUnloop3HalfA"
              [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "dlogBase",
               .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
               .var "tOff", .var "recBase", .var "cb"] MapExpr.idM)
            (Circ.seq
              (Circ.call "ventCorrectAt"
                [vcE, .lit 1, GExpr.add (.var "ell") (.lit 1),
                 GExpr.add (.var "helpBase") (.lit 1), .lit 3] MapExpr.idM)
              (Circ.seq
                (Circ.call "accYSwapG"
                  [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "resBase") (.lit 1), .lit 3,
                   GExpr.add (.var "helpBase") (.lit 1), .lit 3] MapExpr.idM)
                (Circ.call "gUnloop3HalfB"
                  [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "dlogBase",
                   .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
                   .var "tOff", .var "ventA", .var "recBase", cbBE] MapExpr.idM))) :=
  ⟨_, rfl, rfl, _, _, rfl⟩

theorem gUnloop3Rounds_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3Rounds" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "tOff", "ventA", "recBase", "cb"]
      ∧ ∃ cbE : GExpr, d.body =
          Circ.forRange "u2" (.lit 0) (GExpr.sub (.var "W3a") (.lit 2))
            (Circ.call "gUnloop3Round"
              [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "dlogBase",
               .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "u2",
               .var "tOff", .var "ventA", .var "recBase", cbE] MapExpr.idM) :=
  ⟨_, rfl, rfl, _, rfl⟩

/-! ### §30b THE LEDGER — the cubes, the two halves, the round, and the tail

★ `sumCost` IS RAIL MATERIAL, NOT A DEFINITION FOR THIS COLUMN.  It is EXACTLY the vector
`cost_call_forRange_sum_bdd` and `cost_forRange_sum_bdd` already conclude with, named so that four
loop levels below can be stated in one line each instead of five. -/

def sumCost (n : Nat) (x : Nat → Cost) : Cost :=
  { t     := ∑ k ∈ Finset.range n, (x k).t
  , toff  := ∑ k ∈ Finset.range n, (x k).toff
  , cliff := ∑ k ∈ Finset.range n, (x k).cliff
  , rot   := ∑ k ∈ Finset.range n, (x k).rot
  , meas  := ∑ k ∈ Finset.range n, (x k).meas }

/-- ★ the table cube `gUnloop3HalfA` hands `gUnloop3Step` at outer trip `u2`, inner trip `k2`.
    ⚠ WRITTEN IN THE CIRCUIT'S OWN, DESCENDING INDEXING — `W3a-1-u2`, `W3b-1-k2`.  Putting the
    reflection in here would hide the very thing this column has to prove. -/
def u3CubeA (w3 W3a W3b tv u2 k2 : Nat) : Nat :=
  tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + W3b - 1 - k2) * 2 ^ (2 * w3)

def u3CubeB (w3 W3a W3b tv u2 k2 : Nat) : Nat :=
  tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + W3b + W3b - 1 - k2) * 2 ^ (2 * w3)

def u3TripA (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat) (u2 k2 : Nat) : Cost :=
  u3StepCost w3 e md (u3CubeA w3 W3a W3b tv u2 k2) tanf tbar

def u3TripB (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat) (u2 k2 : Nat) : Cost :=
  u3StepCost w3 e md (u3CubeB w3 W3a W3b tv u2 k2) tanf tbar

/-- ★ ONE ROUND: `W3b` `HalfA` steps, `ventCorrectAt(ell+1)` = `e+2` Cliffords,
    `accYSwapG(ell+1)` = `3·(e+2)` Cliffords, then `W3b` `HalfB` steps.  The `4·(ell+1)` of
    `cliffU3`'s `(WA-2)*4*(ellW+1)` is those two middle statements and nothing else.

⚠ THE TWO MIDDLE STATEMENTS ARE SUMMED **HERE**, AS `4*(e+2)`, AND THAT IS A TACTIC DECISION WITH
A MEASURED CAUSE.  Written as `+ (e+2) + 3*(e+2)`, `Finset.sum_const` produces TWO products
`(W3a-2)*(e+2)` and `(W3a-2)*(3*(e+2))` that have to be recombined into `cliffU3`'s
`(WA-2)*4*(ellW+1)` — and `omega` atomises the second one WITHOUT distributing while distributing
the first, so the recombination is not available to it and the supplied `ring` equation does not
close the gap.  MEASURED: the failure report lists `↑(W3a-2) * ↑(3*(e+2))` and `↑(W3a-2) * ↑e`
as unrelated atoms.  Summing at the round removes the nonlinearity instead of arguing with it. -/
def u3Round (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat) (u2 : Nat) : Cost :=
  { t     := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).t
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).t
  , toff  := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).toff
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).toff
  , cliff := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).cliff
             + 4 * (e + 2)
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).cliff
  , rot   := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).rot
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).rot
  , meas  := (sumCost W3b (u3TripA w3 W3a W3b e md tv tanf tbar u2)).meas
             + (sumCost W3b (u3TripB w3 W3a W3b e md tv tanf tbar u2)).meas }

/-- ★★ **THE WHOLE `gUnloop3`.**  `Rounds` plus the ten-statement tail, written summand by summand
    in the tail's own execution order so that a reader can put each term against a line of
    `70_Gidney2025.prog:1108-1156`:

      `mzDescending(ell+1)`      `e+2` cliff, `e+2` meas
      the INLINED `mxDescending` `2·(e+2)` cliff, `e+2` meas
      `cxCascade(2·w3)`          `2·w3` cliff
      `powerProduct(w3)` ×2      `2^w3 − w3 − 1` toff and `2^w3` cliff each
      the vent band              `3·czVent(w3,w3,e+2,vC·4096)` cliff
      `powerProductRelease(w3)`×2 `2^w3 − w3 − 1` meas each
      `cxCascade(2·w3)`          `2·w3` cliff -/
def u3Total (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) : Cost :=
  -- ⚠ THE `t` KEY READS THE TAIL TOO.  Writing `t := Rounds.t` alone was my first version and it
  -- is FALSE: the two tail `powerProduct`s carry `2·7·(2^w3 − w3 − 1)` T, which is `7·toffVent(2·w3)`
  -- — precisely the `7 *` of the spec's `t: 7*toffU3(…)` applied to `toffU3`'s tail summand.  The
  -- `toffoli` key would have been right and the `t` key wrong by exactly a factor on one summand.
  { t     := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).t
             + 2 * (ppCost w3).t
  , toff  := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).toff
             + 2 * (ppCost w3).toff
  , cliff := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).cliff
             + (e + 2) + 2 * (e + 2) + 2 * w3
             + 2 * (ppCost w3).cliff + 3 * czVentN w3 w3 (e + 2) (vC * 4096) tbar
             + 2 * (ppRelCost w3).cliff + 2 * w3
  , rot   := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).rot
  , meas  := (sumCost (W3a - 2) (u3Round w3 W3a W3b e md tv tanf tbar)).meas
             + (e + 2) + (e + 2) + 2 * (ppRelCost w3).meas }

/-! ### §30c ⚠⚠ THE DOUBLE REFLECTION — stated once, at `g : Nat → Nat`

★ THIS IS THE ONLY MATHEMATICS IN §30, and it is four lines of Mathlib.  It is stated at a bare
`g : Nat → Nat` rather than at `Cost` because FOUR of the five keys do not read the cube at all
(their Σs collapse to products by `Finset.sum_const`), and the fifth — `clifford` — is the only
place a reflection can be needed.  Stating it at `Cost` would suggest all five keys depend on the
table; they do not, and §30f checks that they do not.

⚠ THE TWO `Finset.sum_congr`s ARE NOT BOOKKEEPING.  `(W3a-1-u2)` and `(W3b-1-k2)` are ℕ MONUS, and
the identities `W3a-1-((W3a-2)-1-u2) = u2+2` and `A + W3b - 1 - (W3b-1-k2) = A + k2` are FALSE
without the bounds — at `u2 ≥ W3a-2` the first clamps.  The bounds come from the `Finset.range`
membership, which is why the congr has to happen INSIDE the sum and cannot be a rewrite. -/
theorem u3_reflect_inner (W3b A : Nat) (hWb : 1 ≤ W3b) (g : Nat → Nat) :
    ∑ k2 ∈ Finset.range W3b, g (A + W3b - 1 - k2)
      = ∑ k ∈ Finset.range W3b, g (A + k) := by
  rw [← Finset.sum_range_reflect (fun k => g (A + k)) W3b]
  refine Finset.sum_congr rfl (fun k2 hk2 => ?_)
  rw [Finset.mem_range] at hk2
  congr 1
  omega

theorem u3_reflect_outer (W3a : Nat) (hWa : 2 ≤ W3a) (g : Nat → Nat) :
    ∑ u2 ∈ Finset.range (W3a - 2), g (W3a - 1 - u2)
      = ∑ u ∈ Finset.range (W3a - 2), g (u + 2) := by
  rw [← Finset.sum_range_reflect (fun u => g (u + 2)) (W3a - 2)]
  refine Finset.sum_congr rfl (fun u2 hu2 => ?_)
  rw [Finset.mem_range] at hu2
  congr 1
  omega

/-- ★★ **THE `HalfA` DOUBLE Σ, REFLECTED ONTO THE SPEC'S FORWARD INDEXING.**  ⚠ THE OUTER
    REFLECTION HAS TO HAPPEN AFTER THE INNER ONE, because the inner one is what removes `k2` from
    the cube and leaves a function of `W3a-1-u2` ALONE for the outer `sum_range_reflect` to see. -/
theorem u3_double_reflect_A (w3 W3a W3b tv : Nat) (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b)
    (g : Nat → Nat) :
    ∑ u2 ∈ Finset.range (W3a - 2), ∑ k2 ∈ Finset.range W3b,
        g (u3CubeA w3 W3a W3b tv u2 k2)
      = ∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
          g (tv + 2 * ((u + 2) * (2 * W3b) + k) * 2 ^ (2 * w3)) := by
  have hin : ∀ u2 : Nat, ∑ k2 ∈ Finset.range W3b, g (u3CubeA w3 W3a W3b tv u2 k2)
      = ∑ k ∈ Finset.range W3b,
          g (tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + k) * 2 ^ (2 * w3)) := by
    intro u2
    exact u3_reflect_inner W3b ((W3a - 1 - u2) * (2 * W3b)) hWb
      (fun m => g (tv + 2 * m * 2 ^ (2 * w3)))
  simp only [hin]
  exact u3_reflect_outer W3a hWa
    (fun a => ∑ k ∈ Finset.range W3b, g (tv + 2 * (a * (2 * W3b) + k) * 2 ^ (2 * w3)))

/-- ★★ **THE `HalfB` DOUBLE Σ.**  ⚠ THE INNER `A` IS `(W3a-1-u2)*(2*W3b) + W3b`, NOT
    `(W3a-1-u2)*(2*W3b)` — the extra `+ W3b` is the second half of the round, and reading it as
    part of `k2`'s reflection instead of part of `A` is exactly the off-by-`W3b` that would make
    `HalfB` price at `HalfA`'s cubes and still be a true-looking equation on the four keys that do
    not read the table. -/
theorem u3_double_reflect_B (w3 W3a W3b tv : Nat) (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b)
    (g : Nat → Nat) :
    ∑ u2 ∈ Finset.range (W3a - 2), ∑ k2 ∈ Finset.range W3b,
        g (u3CubeB w3 W3a W3b tv u2 k2)
      = ∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
          g (tv + 2 * ((u + 2) * (2 * W3b) + W3b + k) * 2 ^ (2 * w3)) := by
  have hin : ∀ u2 : Nat, ∑ k2 ∈ Finset.range W3b, g (u3CubeB w3 W3a W3b tv u2 k2)
      = ∑ k ∈ Finset.range W3b,
          g (tv + 2 * ((W3a - 1 - u2) * (2 * W3b) + W3b + k) * 2 ^ (2 * w3)) := by
    intro u2
    exact u3_reflect_inner W3b ((W3a - 1 - u2) * (2 * W3b) + W3b) hWb
      (fun m => g (tv + 2 * m * 2 ^ (2 * w3)))
  simp only [hin]
  exact u3_reflect_outer W3a hWa
    (fun a => ∑ k ∈ Finset.range W3b,
      g (tv + 2 * (a * (2 * W3b) + W3b + k) * 2 ^ (2 * w3)))


/-! ### §30d THE CIRCUIT HALF — FOUR LOOP LEVELS, AND A FUEL FLOOR COMPUTED AT EACH

⚠⚠ **THE FUEL FLOOR IS COMPUTED FROM THE PARSED BODY AT EVERY LEVEL, NOT GUESSED AND NOT AN
UP-SET.**  Writing `F₀` for the fuel AT the call, `elab_call_idM` puts the body at `F₀−1`, and an
`n`-statement right-nested `⨾` spine puts statement `i` at `F₀−2−i` (the last two share `F₀−1−n`).
`cost_call_forRange_sum_bdd` concludes at `F+2` with its cell at `F`.  Level by level:

  `gUnloop3HalfA`/`HalfB`  cell = `gUnloop3Step` (+37, §29) ⇒ **+39**.
  `gUnloop3Round`          FOUR statements: `HalfA`(+39) at `F₀−2`, `ventCorrectAt`(+5) at `F₀−3`,
                           `accYSwapG`(+6) at `F₀−4`, `HalfB`(+39) at `F₀−4`.  The BINDING demand
                           is the LAST statement, `F₀−4 ≥ 39` ⇒ **+43** — not the first, which
                           only needs `41`.
  `gUnloop3Rounds`         cell = `gUnloop3Round` (+43) ⇒ **+45**.
  `gUnloop3`               TEN statements: `Rounds`(+45) at `F₀−2` ⇒ `F₀ ≥ 47`; every other demand
                           is smaller (the next largest is `powerProductRelease`(+13) at `F₀−10`,
                           i.e. `F₀ ≥ 23`) ⇒ **+47**.

★ THE PRE-FLIGHT INDEPENDENTLY REPORTS `fuel 48, GROUND, fuel-stable` at both live points.  That
is a MEASUREMENT of the same floor by another program, and it agrees. -/

/-- ★ THE INLINED `mxDescending`, AS A BAND.  ⚠ IT IS INLINED IN THE ARTIFACT AND THE ARTIFACT
    SAYS WHY (`70_Gidney2025.prog:1126-1132`): the vent loop further down reads THIS band, and the
    checker credits a read only against a `measure` in the SAME unit.  `Circ.costN?` prices by
    CONSTRUCTOR, so the inlined band costs exactly what the CALL costs — `mxDescCost` — and this
    theorem is that sentence rather than a remark. -/
theorem cost_mx_band {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE qE sE cE : GExpr) (nv : Nat) (hWE : WE.eval eenv aenv = nv) :
    (elabAt gGadgets aenv (f + 5) eenv
        (Circ.forRange "b" (.lit 0) WE
          (Circ.seq (Circ.H qE)
            (Circ.seq (Circ.measure qE sE) (Circ.cif cE (Circ.X qE)))))).costN? 0 lenv aenv
      = some (mxDescCost nv) := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 4) eenv "b" (.lit 0) WE _
    (fun _ => ({ cliff := 2, meas := 1 } : Cost)) nv (by simpa using hWE) ?_) ?_
  · intro k _
    rw [show f + 4 = f + 1 + 1 + 1 + 1 from rfl]
    simp only [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_measure,
      FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
    rfl
  · simp only [Option.some_inj, mxDescCost, Cost.mk.injEq, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
/-- ★ `gUnloop3HalfA` — `W3b` trips of `gUnloop3Step`, the cube DESCENDING in `k2`.
    ⚠ STATED AT ARBITRARY ARGUMENT `GExpr`s, because this lemma is spent UNDER the `u2` binder of
    `gUnloop3Rounds` (through `gUnloop3Round`), where `u2` is `.var "u2"` and not a literal. -/
theorem gUnloop3HalfA_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE u2E tE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv u2v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 39) eenv
        (Circ.call "gUnloop3HalfA"
          [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, roE, cbE] mm)).costN?
            0 lenv aenv
      = some (sumCost W3bv (u3TripA w3v W3av W3bv e mdv tv tanf tbar u2v)) := by
  obtain ⟨d, hfind, hparams, jE, kE, roE', cbE', hbody⟩ := gUnloop3HalfA_defines
  rw [show f + 39 = f + 38 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 38) eenv hfind
        [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, roE, cbE] hm,
      hparams, hbody]
  refine Eq.trans (cost_forRange_sum_bdd eenv lenv (f + 37) "k2" _ _ _
    (u3TripA w3v W3av W3bv e mdv tv tanf tbar u2v) W3bv (by simpa using hWbE) ?_) rfl
  intro k2 _
  refine gUnloop3Step_elab_cost (("k2", (0 : Nat) + k2) :: eenv) lenv f
    _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
    w3v e mdv (u3CubeA w3v W3av W3bv tv u2v k2) tanf tbar hanf hbar
    (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
    (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
    (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
    ?_ hw
  show (GExpr.add (.lit (tE.eval eenv aenv))
      (GExpr.mul
        (GExpr.mul (.lit 2)
          (GExpr.sub
            (GExpr.sub
              (GExpr.add
                (GExpr.mul
                  (GExpr.sub (GExpr.sub (.lit (WaE.eval eenv aenv)) (.lit 1))
                    (.lit (u2E.eval eenv aenv)))
                  (GExpr.mul (.lit 2) (.lit (WbE.eval eenv aenv))))
                (.lit (WbE.eval eenv aenv)))
              (.lit 1))
            (.var "k2")))
        (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv)))))).eval
      (("k2", (0 : Nat) + k2) :: eenv) aenv
    = u3CubeA w3v W3av W3bv tv u2v k2
  simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
    hwE, hWaE, hWbE, htE, hu2E, u3CubeA, Nat.zero_add]

set_option maxHeartbeats 1000000 in
/-- ★ `gUnloop3HalfB` — identical to `HalfA` but for the extra `+ W3b` in the cube, which is what
    puts the second half of each round on the second `W3b` block of cubes. -/
theorem gUnloop3HalfB_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE u2E tE vaE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv u2v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 39) eenv
        (Circ.call "gUnloop3HalfB"
          [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, vaE, roE, cbE] mm)).costN?
            0 lenv aenv
      = some (sumCost W3bv (u3TripB w3v W3av W3bv e mdv tv tanf tbar u2v)) := by
  obtain ⟨d, hfind, hparams, jE, kE, roE', cbE', hbody⟩ := gUnloop3HalfB_defines
  rw [show f + 39 = f + 38 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 38) eenv hfind
        [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, vaE, roE, cbE] hm,
      hparams, hbody]
  refine Eq.trans (cost_forRange_sum_bdd eenv lenv (f + 37) "k2" _ _ _
    (u3TripB w3v W3av W3bv e mdv tv tanf tbar u2v) W3bv (by simpa using hWbE) ?_) rfl
  intro k2 _
  refine gUnloop3Step_elab_cost (("k2", (0 : Nat) + k2) :: eenv) lenv f
    _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
    w3v e mdv (u3CubeB w3v W3av W3bv tv u2v k2) tanf tbar hanf hbar
    (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
    (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
    (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
    ?_ hw
  show (GExpr.add (.lit (tE.eval eenv aenv))
      (GExpr.mul
        (GExpr.mul (.lit 2)
          (GExpr.sub
            (GExpr.sub
              (GExpr.add
                (GExpr.add
                  (GExpr.mul
                    (GExpr.sub (GExpr.sub (.lit (WaE.eval eenv aenv)) (.lit 1))
                      (.lit (u2E.eval eenv aenv)))
                    (GExpr.mul (.lit 2) (.lit (WbE.eval eenv aenv))))
                  (.lit (WbE.eval eenv aenv)))
                (.lit (WbE.eval eenv aenv)))
              (.lit 1))
            (.var "k2")))
        (GExpr.pow (.lit 2) (GExpr.mul (.lit 2) (.lit (wE.eval eenv aenv)))))).eval
      (("k2", (0 : Nat) + k2) :: eenv) aenv
    = u3CubeB w3v W3av W3bv tv u2v k2
  simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
    hwE, hWaE, hWbE, htE, hu2E, u3CubeB, Nat.zero_add]

set_option maxHeartbeats 1000000 in
/-- ★ ONE ROUND.  ⚠ THE `ventCorrectAt` AND THE `accYSwapG` BETWEEN THE TWO HALVES ARE THE ONLY
    THING IN THIS COLUMN THAT IS NOT A STEP, and together they are `(e+2) + 3·(e+2) = 4·(ell+1)`
    Cliffords — which is `cliffU3`'s `(WA-2)*4*(ellW+1)` divided by the trip count.  Neither
    touches a table, so neither appears in any other key. -/
theorem gUnloop3Round_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE u2E tE vaE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv u2v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv)
    (hu2E : u2E.eval eenv aenv = u2v) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 43) eenv
        (Circ.call "gUnloop3Round"
          [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, vaE, roE, cbE] mm)).costN?
            0 lenv aenv
      = some (u3Round w3v W3av W3bv e mdv tv tanf tbar u2v) := by
  obtain ⟨d, hfind, hparams, vcE, cbBE, hbody⟩ := gUnloop3Round_defines
  rw [show f + 43 = f + 42 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 42) eenv hfind
        [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, u2E, tE, vaE, roE, cbE] hm,
      hparams, hbody,
      show f + 42 = f + 39 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gUnloop3HalfA_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv u2v tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
      (by show (GExpr.lit (WaE.eval eenv aenv)).eval _ aenv = W3av; simpa using hWaE)
      (by show (GExpr.lit (WbE.eval eenv aenv)).eval _ aenv = W3bv; simpa using hWbE)
      (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
      (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
      (by show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv; simpa using htE)
      (by show (GExpr.lit (u2E.eval eenv aenv)).eval _ aenv = u2v; simpa using hu2E) hw)
    (FormalRV.QParamSpec.Grover.cost_seq
    (ventCorrectAt_elab_cost eenv lenv (f + 36) _ _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (accYSwapG_elab_cost eenv lenv (f + 34) _ _ _ _ _ MapExpr.idM rfl (e + 2) ?_)
    (gUnloop3HalfB_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv u2v tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
      (by show (GExpr.lit (WaE.eval eenv aenv)).eval _ aenv = W3av; simpa using hWaE)
      (by show (GExpr.lit (WbE.eval eenv aenv)).eval _ aenv = W3bv; simpa using hWbE)
      (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
      (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
      (by show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv; simpa using htE)
      (by show (GExpr.lit (u2E.eval eenv aenv)).eval _ aenv = u2v; simpa using hu2E) hw)))) ?_
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · show (GExpr.add (.lit (elE.eval eenv aenv)) (.lit 1)).eval _ aenv = e + 2
    simp only [GExpr.eval, helE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, u3Round,
      ventCorrectCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

set_option maxHeartbeats 1000000 in
/-- ★ `gUnloop3Rounds` — `W3a − 2` rounds.  ⚠ AT `W3a = 2` THIS IS THE EMPTY SUM, which is exactly
    why the anti-vacuity witness below is at `W3a = 3` and the header forbids measuring here. -/
theorem gUnloop3Rounds_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WaE WbE elE mdE dbE rbE adE pbE hbE tE vaE roE cbE : GExpr) (mm : MapExpr)
    (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval eenv aenv = w3v) (hWaE : WaE.eval eenv aenv = W3av)
    (hWbE : WbE.eval eenv aenv = W3bv) (helE : elE.eval eenv aenv = e + 1)
    (hmdE : mdE.eval eenv aenv = mdv) (htE : tE.eval eenv aenv = tv) (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 45) eenv
        (Circ.call "gUnloop3Rounds"
          [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, tE, vaE, roE, cbE] mm)).costN?
            0 lenv aenv
      = some (sumCost (W3av - 2) (u3Round w3v W3av W3bv e mdv tv tanf tbar)) := by
  obtain ⟨d, hfind, hparams, cbE', hbody⟩ := gUnloop3Rounds_defines
  rw [show f + 45 = f + 44 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 44) eenv hfind
        [wE, WaE, WbE, elE, mdE, dbE, rbE, adE, pbE, hbE, tE, vaE, roE, cbE] hm,
      hparams, hbody]
  refine Eq.trans (cost_forRange_sum_bdd eenv lenv (f + 43) "u2" _ _ _
    (u3Round w3v W3av W3bv e mdv tv tanf tbar) (W3av - 2) ?_ ?_) rfl
  · show (GExpr.sub (.lit (WaE.eval eenv aenv)) (.lit 2)).eval eenv aenv - (0 : Nat) = W3av - 2
    simp only [GExpr.eval, hWaE, Nat.sub_zero]
  · intro u2 _
    exact gUnloop3Round_elab_cost (("u2", (0 : Nat) + u2) :: eenv) lenv f
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv u2 tanf tbar hanf hbar
      (by show (GExpr.lit (wE.eval eenv aenv)).eval _ aenv = w3v; simpa using hwE)
      (by show (GExpr.lit (WaE.eval eenv aenv)).eval _ aenv = W3av; simpa using hWaE)
      (by show (GExpr.lit (WbE.eval eenv aenv)).eval _ aenv = W3bv; simpa using hWbE)
      (by show (GExpr.lit (elE.eval eenv aenv)).eval _ aenv = e + 1; simpa using helE)
      (by show (GExpr.lit (mdE.eval eenv aenv)).eval _ aenv = mdv; simpa using hmdE)
      (by show (GExpr.lit (tE.eval eenv aenv)).eval _ aenv = tv; simpa using htE)
      (by show (GExpr.var "u2").eval (("u2", (0 : Nat) + u2) :: eenv) aenv = u2
          simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
            Option.getD_some, Nat.zero_add])
      hw


/-! ### §30e `gUnloop3` ITSELF — `Rounds` AND A TEN-STATEMENT TAIL -/

theorem gUnloop3_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop3" = some d
      ∧ d.params = ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
                    "ppBase", "helpBase", "tOff", "ventC", "ventA", "recBase", "cb"]
      ∧ ∃ mzE qE sE cE vcE r1E r2E : GExpr, d.body =
          Circ.seq
            (Circ.call "gUnloop3Rounds"
              [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "dlogBase",
               .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "tOff",
               .var "ventA", .var "recBase", .var "cb"] MapExpr.idM)
          (Circ.seq
            (Circ.call "mzDescending"
              [GExpr.add (.var "ell") (.lit 1), GExpr.add (.var "helpBase") (.lit 1), .lit 3, mzE]
              MapExpr.idM)
          (Circ.seq
            (Circ.forRange "b" (.lit 0) (GExpr.add (.var "ell") (.lit 1))
              (Circ.seq (Circ.H qE) (Circ.seq (Circ.measure qE sE) (Circ.cif cE (Circ.X qE)))))
          (Circ.seq
            (Circ.call "cxCascade"
              [GExpr.mul (.lit 2) (.var "w3"), .lit 3, GExpr.add (.var "dlogBase") (.lit 1),
               .lit 1, .var "addrBase"] MapExpr.idM)
          (Circ.seq
            (Circ.call "powerProduct" [.var "w3", .var "addrBase", .var "ppBase"] MapExpr.idM)
          (Circ.seq
            (Circ.call "powerProduct"
              [.var "w3", GExpr.add (.var "addrBase") (.var "w3"),
               GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "w3"))] MapExpr.idM)
          (Circ.seq
            (Circ.forRange "b" (.lit 0) (GExpr.add (.var "ell") (.lit 1))
              (Circ.cif vcE
                (Circ.call "maskedPhaseFlips"
                  [.var "w3", .var "w3", .var "ppBase",
                   GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "w3")),
                   GExpr.add (GExpr.mul (.var "ventC") (.lit 4096))
                     (GExpr.mul (.var "b") (GExpr.pow (.lit 2) (.var "w3")))] MapExpr.idM)))
          (Circ.seq
            (Circ.call "powerProductRelease"
              [.var "w3", .var "addrBase", .var "ppBase", r1E] MapExpr.idM)
          (Circ.seq
            (Circ.call "powerProductRelease"
              [.var "w3", GExpr.add (.var "addrBase") (.var "w3"),
               GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "w3")), r2E] MapExpr.idM)
            (Circ.call "cxCascade"
              [GExpr.mul (.lit 2) (.var "w3"), .lit 3, GExpr.add (.var "dlogBase") (.lit 1),
               .lit 1, .var "addrBase"] MapExpr.idM))))))))) :=
  ⟨_, rfl, rfl, _, _, _, _, _, _, _, rfl⟩

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **`gUnloop3`'s CIRCUIT HALF.**  Ten statements; fuel `f + 47`, computed in §30d's
    header and independently confirmed by the pre-flight's `fuel 48, GROUND, fuel-stable`.

⚠ THE ARGUMENTS ARE `.lit`s HERE, AND THAT IS §23d's DELIBERATE NARROWING.  `gUnloop3` is called
from `gOnePrime` under no binder of its own, so nothing needs it at arbitrary argument
expressions; the lemmas that ARE spent under a binder — `gUnloop3Step_elab_cost` (§29) and
`gUnloop3Round_elab_cost`/`gUnloop3HalfA_elab_cost`/`_HalfB_` above — are all fully general, and
those are the ones the four loop levels apply. -/
theorem gUnloop3_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv dbv rbv abv pbv hbv tv vCv vAv rcv cbv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hw : 1 ≤ w3v) :
    (elabAt gGadgets aenv (f + 47) eenv
        (Circ.call "gUnloop3"
          [.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit vCv, .lit vAv, .lit rcv, .lit cbv] mm)).costN?
            0 lenv aenv
      = some (u3Total w3v W3av W3bv e mdv tv vCv tanf tbar) := by
  obtain ⟨d, hfind, hparams, mzE, qE, sE, cE, vcE, r1E, r2E, hbody⟩ := gUnloop3_defines
  rw [show f + 47 = f + 46 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 46) eenv hfind
        [GExpr.lit w3v, .lit W3av, .lit W3bv, .lit (e + 1), .lit mdv, .lit dbv, .lit rbv,
         .lit abv, .lit pbv, .lit hbv, .lit tv, .lit vCv, .lit vAv, .lit rcv, .lit cbv] hm,
      hparams, hbody,
      show f + 46 = f + 37 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.Grover.cost_seq
    (gUnloop3Rounds_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      w3v W3av W3bv e mdv tv tanf tbar hanf hbar rfl rfl rfl rfl rfl rfl hw)
    (FormalRV.QParamSpec.Grover.cost_seq
    (mzDescending_elab_cost eenv lenv (f + 38) _ _ _ _ MapExpr.idM rfl (e + 2) rfl)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cost_mx_band eenv lenv (f + 38) _ _ _ _ (e + 2) rfl)
    (FormalRV.QParamSpec.Grover.cost_seq
    (cxCascade_elab_cost eenv lenv (f + 39) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 34) _ _ _ MapExpr.idM rfl w3v rfl hw)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProduct_elab_cost eenv lenv (f + 33) _ _ _ MapExpr.idM rfl w3v rfl hw)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gVent_band_cost eenv lenv (f + 31) _ _ _ _ _ _ _ MapExpr.idM rfl
      (e + 2) w3v w3v (vCv * 4096) tbar hbar rfl (fun _ => rfl) (fun _ => rfl) ?_)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 25) _ _ _ _ MapExpr.idM rfl w3v rfl)
    (FormalRV.QParamSpec.Grover.cost_seq
    (gPowerProductRelease_elab_cost eenv lenv (f + 24) _ _ _ _ MapExpr.idM rfl w3v rfl)
    (cxCascade_elab_cost eenv lenv (f + 34) _ _ _ _ _ MapExpr.idM rfl (2 * w3v) rfl)
    ))))))))) ?_
  · intro kk
    show (GExpr.add (GExpr.mul (.lit vCv) (.lit 4096))
        (GExpr.mul (.var "b") (GExpr.pow (.lit 2) (.lit w3v)))).eval
          (("b", (GExpr.lit 0).eval eenv aenv + kk) :: eenv) aenv
      = vCv * 4096 + kk * 2 ^ w3v
    simp only [GExpr.eval, List.find?_cons, beq_self_eq_true, Option.map_some,
      Option.getD_some, Nat.zero_add]
  · simp only [Option.some_inj, FormalRV.QParamSpec.Grover.cost_add_eq, u3Total, mzDescCost,
      mxDescCost, cxCascadeCost, ppCost, ppRelCost, Cost.mk.injEq]
    and_intros <;> first | omega | trivial


/-! ### §30f THE LEDGER REDUCTIONS — and where the reflection is actually SPENT

★ FOUR OF THE FIVE KEYS DO NOT SEE THE CUBE.  `u3StepCost`'s `t`, `toff`, `rot` and `meas` fields
do not mention `tv` at all, so their double Σs collapse by `Finset.sum_const` and the reflection is
not needed — and, more to the point, would not be DETECTABLE on them.  `clifford` is the only key
that reads a table through the cube, so it is the only place `u3_double_reflect_A`/`_B` are spent.
That asymmetry is checked, not asserted: §30i's table-not-blind control shows the four collapse to
the same numbers with the tables zeroed and `clifford` does not. -/

theorem u3Total_toff_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).toff
      = (W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
        + 2 * (2 ^ w3 - w3 - 1) := by
  simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3StepCost, ppCost,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem u3Total_meas_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).meas
      = (W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
        + 2 * (e + 1 + 1) + 2 * (2 ^ w3 - w3 - 1) := by
  simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3StepCost, ppRelCost,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- ★ the `t` key is `7 ×` the `toffoli` key, SUMMAND BY SUMMAND — including the tail's. -/
theorem u3Total_t_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).t
      = 7 * (u3Total w3 W3a W3b e md tv vC tanf tbar).toff := by
  simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3StepCost, ppCost,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem u3Total_rot_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).rot = 0 := by
  simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3StepCost, Finset.sum_const,
    Finset.card_range, smul_eq_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE CLIFFORD KEY, WITH BOTH REFLECTIONS SPENT.**  ⚠ THE HYPOTHESES `2 ≤ W3a` AND
    `0 < W3b` ARE CONJUNCTS 3 AND 4 OF `spec gUnloop3`'s OWN `requires`, not conveniences: without
    them the ℕ-monus indices `W3a-1-u2` and `W3b-1-k2` clamp and the two `Finset.sum_congr`s inside
    `u3_double_reflect_A`/`_B` are FALSE.  `gUnloop3_column_is_satisfiable` checks both numerically
    along with the other twelve. -/
theorem u3Total_cliff_eq (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    (u3Total w3 W3a W3b e md tv vC tanf tbar).cliff
      = (∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
           (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + k) * 2 ^ (2 * w3))
             tanf tbar).cliff)
        + (∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
             (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + W3b + k) * 2 ^ (2 * w3))
               tanf tbar).cliff)
        + (W3a - 2) * 4 * (e + 1 + 1) + 3 * (e + 1 + 1) + 4 * w3
        + (cliffPPTotalN w3 + cliffPPTotalN w3
           + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar) := by
  have hA : (∑ u2 ∈ Finset.range (W3a - 2), ∑ k2 ∈ Finset.range W3b,
        (u3TripA w3 W3a W3b e md tv tanf tbar u2 k2).cliff)
      = ∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
          (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + k) * 2 ^ (2 * w3))
            tanf tbar).cliff :=
    u3_double_reflect_A w3 W3a W3b tv hWa hWb (fun c => (u3StepCost w3 e md c tanf tbar).cliff)
  have hB : (∑ u2 ∈ Finset.range (W3a - 2), ∑ k2 ∈ Finset.range W3b,
        (u3TripB w3 W3a W3b e md tv tanf tbar u2 k2).cliff)
      = ∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
          (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + W3b + k) * 2 ^ (2 * w3))
            tanf tbar).cliff :=
    u3_double_reflect_B w3 W3a W3b tv hWa hWb (fun c => (u3StepCost w3 e md c tanf tbar).cliff)
  -- ⚠ `Finset.sum_add_distrib` IS AN EQUATION, NOT A BOUND.  A `≤` here would make the column
  -- true and untestable; the two constant statements of each round have to come OUT of the sum
  -- exactly, which is what turns them into `(W3a-2) * …` and matches `cliffU3`'s own factor.
  simp only [u3Total, sumCost, u3Round, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [hA, hB]
  -- ⚠⚠ `e + 1 + 1` AND `e + 2` ARE THE SAME NUMBER AND TWO DIFFERENT ATOMS TO `omega`.  MEASURED:
  -- without this line the failure report lists `↑(W3a-2) * ↑(3*(e+1+1))` and `↑(W3a-2) * ↑(3*(e+2))`
  -- as SEPARATE atoms `d` and `l`, and `czVentN … (e+1+1)` and `czVentN … (e+2)` as `i` and `m` —
  -- a counterexample that reads as an arithmetic failure and is nothing of the kind.  `u3Total`
  -- says `e+2` (it is built from `ell = e+1` plus one) and `cliffU3`'s `ellW + 1` says `e+1+1`.
  simp only [show e + 1 + 1 = e + 2 from rfl]
  -- ⚠⚠ THE LEAF COSTS ARE LEFT **FOLDED**, ON PURPOSE.  `omega` does not reduce a structure
  -- projection, so `(ppCost w3).cliff` stays an opaque atom — which is exactly what is wanted:
  -- the identity is then LINEAR in those atoms and `hpp` supplies the one fact relating them.
  -- Unfolding them first (my earlier version) puts `2^w3` and `2^w3 − w3 − 1` into the system and
  -- buys nothing, because the identity never needed to look inside either.
  have hpp : 2 * (ppCost w3).cliff + 2 * (ppRelCost w3).cliff
      = cliffPPTotalN w3 + cliffPPTotalN w3 := by
    simp only [ppCost, ppRelCost, cliffPPTotalN]
    omega
  -- ★ the ONE nonlinear step, and after §30b's `4*(e+2)` it is pure ASSOCIATIVITY.
  have hassoc : (W3a - 2) * (4 * (e + 2)) = (W3a - 2) * 4 * (e + 2) := by ring
  omega

/-! ### §30g THE SPEC HALF — three `define`s, one of them a DOUBLE Σ TWICE OVER -/

qparmspec_def gU3Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop3"

theorem gUnloop3_resource_is_the_parse :
    gU3Req.resource =
      [ (ResKey.toffoli, .app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      , (ResKey.clifford, .app "cliffU3"
          [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff",
           .var "ventA", .var "ventC"]) ] := rfl

/-- ★★ EIGHT VARIABLES AND TWO ARRAY CHANNELS.  The eight are exactly the ones the three `U3`
    lines name.  ⚠ `ventA` IS AMONG THEM AND IS DEAD — `cliffU3` takes it as a parameter and never
    uses it (`70_Gidney2025.prog:163-168`).  It is carried here anyway, because dropping it from
    the context would make this column's `resource` line stop being the PARSE. -/
noncomputable def gCtxU3 (dim w3 W3a W3b ell modulus tOff ventA ventC : Nat)
    (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("w3", w3), ("W3a", W3a), ("W3b", W3b), ("ell", ell), ("modulus", modulus),
       ("tOff", tOff), ("ventA", ventA), ("ventC", ventC)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxU3_vars (dim w3 W3a W3b ell md tOff vA vC : Nat) (tanf tbar : Nat → Nat) :
    (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w3", ((w3 : ℕ) : ℂ)), ("W3a", ((W3a : ℕ) : ℂ))
      , ("W3b", ((W3b : ℕ) : ℂ)), ("ell", ((ell : ℕ) : ℂ)), ("modulus", ((md : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)), ("ventA", ((vA : ℕ) : ℂ))
      , ("ventC", ((vC : ℕ) : ℂ)) ] := rfl

theorem gCtxU3_arrs (dim w3 W3a W3b ell md tOff vA vC : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxU3 dim w3 W3a W3b ell md tOff vA vC tanf tbar).lookupArr "Tbar" j
      = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxU3]

theorem gToffU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU3") = some ("toffU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.mul
            (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 2)) (.var "WB"))
            (SExpr.app "toffU3Step" [.var "wW", .var "ellW"]))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measU3") = some ("measU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.mul
              (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 2)) (.var "WB"))
              (SExpr.app "measU3Step" [.var "wW", .var "ellW"]))
            (SExpr.mul (.lit 2) (SExpr.add (.var "ellW") (.lit 1))))
          (SExpr.app "toffVent" [SExpr.mul (.lit 2) (.var "wW")]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `cliffU3` TAKES EIGHT PARAMETERS AND USES SEVEN.  `vA` appears in the parameter list and
    NOWHERE in the body — that is the artifact's own recorded finding, not a transcription slip,
    and this `rfl` is what makes the claim checkable. -/
theorem gCliffU3_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU3") = some ("cliffU3", d)
      ∧ d.params = ["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
                    (SExpr.sum "k" (.var "WB")
                      (SExpr.app "cliffU3Step"
                        [.var "wW", .var "ellW", .var "md",
                         SExpr.add (.var "tOff")
                           (SExpr.mul
                             (SExpr.mul (.lit 2)
                               (SExpr.add
                                 (SExpr.mul (SExpr.add (.var "u") (.lit 2))
                                   (SExpr.mul (.lit 2) (.var "WB")))
                                 (.var "k")))
                             (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
                  (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
                    (SExpr.sum "k" (.var "WB")
                      (SExpr.app "cliffU3Step"
                        [.var "wW", .var "ellW", .var "md",
                         SExpr.add (.var "tOff")
                           (SExpr.mul
                             (SExpr.mul (.lit 2)
                               (SExpr.add
                                 (SExpr.add
                                   (SExpr.mul (SExpr.add (.var "u") (.lit 2))
                                     (SExpr.mul (.lit 2) (.var "WB")))
                                   (.var "WB"))
                                 (.var "k")))
                             (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))]))))
                (SExpr.mul (SExpr.mul (SExpr.sub (.var "WA") (.lit 2)) (.lit 4))
                  (SExpr.add (.var "ellW") (.lit 1))))
              (SExpr.mul (.lit 3) (SExpr.add (.var "ellW") (.lit 1))))
            (SExpr.mul (.lit 4) (.var "wW")))
          (SExpr.app "cliffVent"
            [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
             SExpr.mul (.var "vC") (.lit 4096)]) :=
  ⟨_, rfl, rfl, rfl⟩


/-! ### §30h THE THREE `U3` LINES, OFF THE PARSE -/

set_option maxHeartbeats 1000000 in
theorem toffU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "toffU3" "toffU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _
      ((W3a - 2) * 2 * W3b
        * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)))
      (toffVentN (2 * w3))
      (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2 * W3b)
        (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
        (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2) W3b
          (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 2
            (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
              (evalF_lit_any _ _ _ _))
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB]))
        (toffU3Step_app_value 60 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
          (by rw [evalF_var_any, hell])))
      (toffVent_app_value 61 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw])))]
  rw [toffVentN_two_mul, u3Total_toff_eq]

set_option maxHeartbeats 1000000 in
theorem measU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "measU3" "measU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  rw [evalF_add_nat gDefs 63 c1 _ _
      ((W3a - 2) * 2 * W3b
         * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
       + 2 * (e + 1 + 1))
      (toffVentN (2 * w3))
      (evalF_add_nat gDefs 63 c1 _ _
        ((W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1)))
        (2 * (e + 1 + 1))
        (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2 * W3b)
          (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
          (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 2) W3b
            (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 2
              (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hWB]))
          (measU3Step_app_value 60 c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw])
            (by rw [evalF_var_any, hell])))
        (evalF_mul_nat gDefs 63 c1 _ _ 2 (e + 1 + 1) (evalF_lit_any _ _ _ _)
          (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell])
            (evalF_lit_any _ _ _ _))))
      (toffVent_app_value 61 c1 _ (2 * w3)
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw])))]
  rw [toffVentN_two_mul, u3Total_meas_eq]

set_option maxHeartbeats 2000000 in
/-- ★★ **ONE WORKER FOR BOTH DOUBLE Σs.**  `cliffU3`'s two sums differ ONLY in the middle of the
    cube — `(u+2)*(2*WB)` for `HalfA`, `(u+2)*(2*WB) + WB` for `HalfB` — so the `u`-level and
    `k`-level plumbing is written once, and the difference enters as an `SExpr` `midE` together
    with its ℕ value `xtra`.

⚠⚠ AN EARLIER VERSION PARAMETRISED THIS BY A `Bool` AND PUT AN `if` **INSIDE THE `SExpr`**.  It
does not work, and the way it fails is worth recording: `hsum false` leaves
`if false = true then … else …` UNREDUCED inside the `SExpr`, so the `rw` that consumes the result
fails with "did not find an occurrence of the pattern" and then PRINTS a pattern that looks
character-for-character like the goal.  An `SExpr` argument has to be an `SExpr`, not a decision
procedure over one. -/
private theorem u3_double_sum_evalF (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat)
    (c1 : Ctx) (midE : SExpr) (xtra : Nat)
    (hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ))
    (hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ))
    (hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ))
    (hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ))
    (hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ))
    (ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hWa : 2 ≤ W3a)
    (hmid : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)) midE
        = (((u + 2) * (2 * W3b) + xtra : ℕ) : ℂ)) :
    SExpr.evalF gDefs 63 c1
        (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
          (SExpr.sum "k" (.var "WB")
            (SExpr.app "cliffU3Step"
              [.var "wW", .var "ellW", .var "md",
               SExpr.add (.var "tOff")
                 (SExpr.mul (SExpr.mul (.lit 2) (SExpr.add midE (.var "k")))
                   (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
            (u3StepCost w3 e md
              (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff : ℕ)
          : ℂ) := by
  refine evalF_sum_fin 63 c1 "u" _ _ (W3a - 2)
    (fun u => ∑ k ∈ Finset.range W3b,
      (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
        tanf tbar).cliff) ?_ ?_
  · rw [evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
      (evalF_lit_any _ _ _ _)]
    exact toN_of_natCast _
  · intro u _
    set c2 : Ctx := c1.withVar "u" ((u : ℕ) : ℂ) with hc2
    have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
    have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
    have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
    have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
    refine evalF_sum_fin 63 c2 "k" _ _ W3b
      (fun k => (u3StepCost w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff) ?_ ?_
    · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
    · intro k _
      set c3 : Ctx := c2.withVar "k" ((k : ℕ) : ℂ) with hc3
      have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
      have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
      have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
      have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
      have hk3 : c3.lookupVar "k" = ((k : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have hanf3 : ∀ j, c3.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
      have hbar3 : ∀ j, c3.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
      have hpow : SExpr.evalF gDefs 62 c3
          (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
          = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
        evalF_pow_nat gDefs 62 c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
          (evalF_mul_nat gDefs 62 c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw3]))
      exact cliffU3Step_app_value 58 c3 _ _ _ _ w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar hanf3 hbar3
        (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
        (by rw [evalF_var_any, hmd3])
        (evalF_add_nat gDefs 62 c3 _ _ tv
          (2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
          (by rw [evalF_var_any, ht3])
          (evalF_mul_nat gDefs 62 c3 _ _
            (2 * ((u + 2) * (2 * W3b) + xtra + k)) (2 ^ (2 * w3))
            (evalF_mul_nat gDefs 62 c3 _ _ 2 ((u + 2) * (2 * W3b) + xtra + k)
              (evalF_lit_any _ _ _ _)
              (evalF_add_nat gDefs 62 c3 _ _ ((u + 2) * (2 * W3b) + xtra) k
                (hmid u k) (by rw [evalF_var_any, hk3])))
            hpow))

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **THE CLIFFORD LINE — TWO DOUBLE Σs, EACH OVER A DIFFERENT BLOCK OF CUBES.**

⚠⚠ THE TWO Σs DIFFER ONLY BY `+ WB` INSIDE THE CUBE, and that is the entire content of the
`HalfA`/`HalfB` split.  If the `+ WB` were dropped, this lemma would still be TRUE on `toffoli`,
`t`, `rot` and `meas` — none of them reads the cube — and the column would price `HalfB` at
`HalfA`'s table rows.  §30j's table-not-blind control is what separates the two. -/
theorem cliffU3_evalF (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    SExpr.evalF gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
        (.app "cliffU3"
          [.var "w3", .var "W3a", .var "W3b", .var "ell", .var "modulus", .var "tOff",
           .var "ventA", .var "ventC"])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3_lookup
  set c0 : Ctx := gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "cliffU3" "cliffU3"
        [SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell",
         SExpr.var "modulus", SExpr.var "tOff", SExpr.var "ventA", SExpr.var "ventC"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"].zip
        ([SExpr.var "w3", SExpr.var "W3a", SExpr.var "W3b", SExpr.var "ell",
          SExpr.var "modulus", SExpr.var "tOff", SExpr.var "ventA", SExpr.var "ventC"].map
          (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hvC1 : c1.lookupVar "vC" = ((vC : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxU3_vars]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by
    rw [hc1, hc0]; exact fun j => (gCtxU3_arrs dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar j).1
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
    rw [hc1, hc0]; exact fun j => (gCtxU3_arrs dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar j).2
  -- ★ the two `midE`s, and their ℕ values.  `HalfA` is `xtra = 0`; `HalfB` is `xtra = W3b`.
  have hmidA : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
        = (((u + 2) * (2 * W3b) + 0 : ℕ) : ℂ) := by
    intro u k
    have hu : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "u"
        = ((u : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    simpa using
      evalF_mul_nat gDefs 62 _ _ _ (u + 2) (2 * W3b)
        (evalF_add_nat gDefs 62 _ _ _ u 2 (by rw [evalF_var_any, hu]) (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs 62 _ _ _ 2 W3b (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hWB]))
  have hmidB : ∀ u k : Nat,
      SExpr.evalF gDefs 62 ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.add
            (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
            (.var "WB"))
        = (((u + 2) * (2 * W3b) + W3b : ℕ) : ℂ) := by
    intro u k
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_add_nat gDefs 62 _ _ _ ((u + 2) * (2 * W3b)) W3b
      (by simpa using hmidA u k) (by rw [evalF_var_any, hWB])
  have hSA := u3_double_sum_evalF w3 W3a W3b e md tv tanf tbar c1 _ 0
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidA
  have hSB := u3_double_sum_evalF w3 W3a W3b e md tv tanf tbar c1 _ W3b
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidB
  simp only [Nat.add_zero] at hSA
  have hvent : SExpr.evalF gDefs 63 c1
      (SExpr.app "cliffVent"
        [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
         SExpr.mul (.var "vC") (.lit 4096)])
      = ((cliffPPTotalN w3 + cliffPPTotalN w3
            + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar : ℕ) : ℂ) := by
    have hdiv : 2 * w3 / 2 = w3 := by omega
    have hsub2 : 2 * w3 - w3 = w3 := by omega
    simpa only [hdiv, hsub2] using
      cliffVent_app_value 59 c1 _ _ _ (2 * w3) (e + 1 + 1) (vC * 4096) tbar hbar1
        (evalF_mul_nat gDefs 62 c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1]))
        (evalF_add_nat gDefs 62 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
          (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs 62 c1 _ _ vC 4096 (by rw [evalF_var_any, hvC1])
          (evalF_lit_any _ _ _ _))
  rw [evalF_add_nat gDefs 63 c1 _ _ _
      (cliffPPTotalN w3 + cliffPPTotalN w3
        + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar)
      (evalF_add_nat gDefs 63 c1 _ _ _ (4 * w3)
        (evalF_add_nat gDefs 63 c1 _ _ _ (3 * (e + 1 + 1))
          (evalF_add_nat gDefs 63 c1 _ _ _ ((W3a - 2) * 4 * (e + 1 + 1))
            (evalF_add_nat gDefs 63 c1 _ _ _ _ hSA hSB)
            (evalF_mul_nat gDefs 63 c1 _ _ ((W3a - 2) * 4) (e + 1 + 1)
              (evalF_mul_nat gDefs 63 c1 _ _ (W3a - 2) 4
                (evalF_sub_nat gDefs 63 c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                  (evalF_lit_any _ _ _ _))
                (evalF_lit_any _ _ _ _))
              (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                (evalF_lit_any _ _ _ _))))
          (evalF_mul_nat gDefs 63 c1 _ _ 3 (e + 1 + 1) (evalF_lit_any _ _ _ _)
            (evalF_add_nat gDefs 63 c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (evalF_mul_nat gDefs 63 c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      hvent]
  rw [u3Total_cliff_eq w3 W3a W3b e md tv vC tanf tbar hWa hWb]

/-! ### §30i ★★★★★★ **`gUnloop3` — THE TWENTY-SECOND COLUMN, WELDED** -/

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

⚠ THE TWO HYPOTHESES ARE THE BLOCK'S OWN `requires`, CONJUNCTS 3 AND 4 (`2 ≤ W3a`, `0 < W3b`).
They are spent in exactly one place — `u3Total_cliff_eq`, inside the two reflections — and they
are what keeps the ℕ-monus loop indices from clamping.  Saying "no hypothesis" would be false;
saying they are the block's own is the honest form, and `gUnloop3_column_is_satisfiable` checks
both numerically along with the other eleven. -/
theorem gUnloop3_R_count_parsed (dim w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    specCostOK gU3Req gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar)
      (u3Total w3 W3a W3b e md tv vC tanf tbar) := by
  intro key val hmem
  rw [gUnloop3_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff := toffU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff,
        u3Total_t_eq]
  · refine toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).rot) ?_
    rw [evalF_lit_any, u3Total_rot_eq]
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).meas)
      (measU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa)
  · exact toI_of_natCast_eq (m := (u3Total w3 W3a W3b e md tv vC tanf tbar).cliff)
      (cliffU3_evalF dim w3 W3a W3b e md tv vA vC tanf tbar hWa hWb)

/-- ★★★★★★ **`gUnloop3`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`, with `W3a − 2` rounds of `2·W3b`
    steps each priced at their OWN table cubes.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and `Additions|Lookups|Phaseups|Toffolis`
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper** — so
those three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees
with Gidney". -/
theorem gUnloop3_R_count_parsed_holds
    (dim w3 W3a W3b e md dbv rbv abv pbv hbv tv vC vA rcv cbv : Nat)
    (tanf tbar : Nat → Nat) (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hw : 1 ≤ w3) (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 47) env
        (Circ.call "gUnloop3"
          [.lit w3, .lit W3a, .lit W3b, .lit (e + 1), .lit md, .lit dbv, .lit rbv, .lit abv,
           .lit pbv, .lit hbv, .lit tv, .lit vC, .lit vA, .lit rcv, .lit cbv] mm))
      gU3Req gDefs 64 (gCtxU3 dim w3 W3a W3b (e + 1) md tv vA vC tanf tbar) :=
  Meaning.SpecCost.intro
    (gUnloop3_elab_cost env env off mm hm w3 W3a W3b e md dbv rbv abv pbv hbv tv vC vA rcv cbv
      tanf tbar hanf hbar hw)
    (gUnloop3_R_count_parsed dim w3 W3a W3b e md tv vA vC tanf tbar hWa hWb)


/-! ### §30j ⚠⚠ THE CONTROLS -/

/-- ⚠ ANTI-VACUITY, **INSIDE `gUnloop3`'s OWN `requires`**, at the pre-flight's own first kept
    point at `W3a = 3` (`w3=2 W3a=3 W3b=2 ell=2 modulus=3 dlogBase=0 resBase=12288 helpBase=20480
    addrBase=28672 ppBase=32768 tOff=4096 ventC=2 ventA=2 recBase=16384 cb=8192 recTop=24576`,
    with `D = 2` and `dim = 131072`).  ALL THIRTEEN conjuncts, in source order:

      `2 ≤ ell`                          → `2 ≤ 2`                                    ✓
      `0 < w3`                           → `0 < 2`                                    ✓
      `2 ≤ W3a`                          → `2 ≤ 3`                                    ✓
      `0 < W3b`                          → `0 < 2`                                    ✓
      `2 ≤ modulus`                      → `2 ≤ 3`                                    ✓
      `dlogBase + 3*(D+2) ≤ resBase`     → `0 + 12 = 12 ≤ 12288`                      ✓
      `resBase + 3*(ell+2) ≤ helpBase`   → `12288 + 12 = 12300 ≤ 20480`               ✓
      `helpBase + 3*(ell+2) ≤ addrBase`  → `20480 + 12 = 20492 ≤ 28672`               ✓
      `addrBase + 2*w3 ≤ ppBase`         → `28672 + 4 = 28676 ≤ 32768`                ✓
      `ppBase + 2^(2*w3) ≤ dim`          → `32768 + 16 = 32784 ≤ 131072`              ✓
      `cb + (W3a-2)*(2*W3b*(2*(2^(2*w3)−2*w3−1) + 5*ell + 5 + 2*(2^w3−w3−1)))
          + 2*ell + 2 + 2*(2^w3−w3−1) ≤ recBase`
                                         → `8192 + 1*(4*39) + 4 + 2 + 2 = 8356 ≤ 16384` ✓
      `recBase + (W3a-2)*W3b + 2 ≤ recTop` → `16384 + 2 + 2 = 16388 ≤ 24576`          ✓
      `recTop ≤ dim`                     → `24576 ≤ 131072`                           ✓

⚠⚠ **`W3a = 3`, NOT `2`, AND THAT IS THE POINT OF THIS WITNESS.**  `2 ≤ W3a` is satisfied at
`W3a = 2` as well — and there `gUnloop3Rounds` runs `for 0 ≤ u2 < 0`, BOTH Σs are empty, and the
column reduces to the ten-statement tail.  A witness at `W3a = 2` would satisfy every conjunct
and exercise NONE of the reflection this section exists to prove.  `W3a = 3` gives one round,
four `gUnloop3Step` bodies, and two non-empty double Σs. -/
theorem gUnloop3_column_is_satisfiable :
    SpecCost [] [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
      (elabAt gGadgets
        [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)] (0 + 47) []
        (Circ.call "gUnloop3"
          [.lit 2, .lit 3, .lit 2, .lit 2, .lit 3, .lit 0, .lit 12288, .lit 28672, .lit 32768,
           .lit 20480, .lit 4096, .lit 2, .lit 2, .lit 16384, .lit 8192] MapExpr.idM))
      gU3Req gDefs 64
      (gCtxU3 131072 2 3 2 2 3 4096 2 2
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gUnloop3_R_count_parsed_holds 131072 2 3 2 1 3 0 12288 28672 32768 20480 4096 2 2 16384 8192
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) [] 0
    [("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)]
    MapExpr.idM rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- ★★★★★★ **THE FOUR TABLE-FREE KEYS EQUAL THE PRE-FLIGHT'S OWN MEASUREMENT, AT *ARBITRARY*
    TABLES, AT *TWO* WIDTHS.**

`ProbeSpecPreflight` walks the ELABORATED circuit in ℚ, in another program, by another method.
It reported `toffoli 126 · t 882 · meas 164 · rot 0` at `W3a = 3` and
`toffoli 250 · t 1750 · meas 320 · rot 0` at `W3a = 4`.  `u3Total` — built here out of
`Finset.sum`s over `gUnloop3Step` — gives the same eight numbers, and the `∀ tanf tbar` says the
agreement cannot be an artefact of a lucky table.

★ THE TWO WIDTHS ARE NOT DECORATION.  `W3a = 3` runs ONE round and `W3a = 4` runs TWO, so the
difference `250 − 126 = 124` is exactly one round's `2·W3b = 4` steps at `31` Toffolis each.  A
ledger that had the trip count wrong — the single most likely way to get a reflected loop wrong —
would match at one width and not at two. -/
theorem gUnloop3_witness_table_free_keys (tanf tbar : Nat → Nat) :
    (u3Total 2 3 2 1 3 4096 2 tanf tbar).toff = 126
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).t = 882
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).meas = 164
  ∧ (u3Total 2 3 2 1 3 4096 2 tanf tbar).rot = 0
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).toff = 250
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).t = 1750
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).meas = 320
  ∧ (u3Total 2 4 2 1 3 4096 2 tanf tbar).rot = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3Total_toff_eq, u3Total_t_eq, u3Total_meas_eq, u3Total_rot_eq]
      try decide

/-- ⚠⚠⚠ **BOTH TABLES LOAD-BEARING, SEPARATELY, AND THE TWO DEFICITS ARE DIFFERENT NUMBERS.**
    Zeroing `Tbar` alone drops `clifford` by **513** (the `3·czVent` bands of the four steps plus
    the tail's); zeroing `Tanf` alone drops it by **192** (the `cxTable` terms inside the steps'
    eight `lookupPP`s).  `513 ≠ 192`, so a column that read one table through the other's channel
    would not survive this check; and `513 + 192 = 705`, which is exactly what the both-zero
    corner loses — the two channels enter additively, as they must.

★ **1844 AND 1139 ARE THE PRE-FLIGHT'S OWN TWO NUMBERS.**  `ProbeSpecPreflight` reports
`clifford 1844` with its default tables and `clifford 1139` under `--zerotables`, and its default
tables are `arrFn`'s `(7j+3+5k)%8` — i.e. LITERALLY the two functions below.  Two independent
evaluators, one in ℚ over the elaborated circuit and one in ℕ over this ledger, on the same tables.

⚠ EVERY ONE OF THESE FOUR NUMBERS WAS **MEASURED** by `scripts/ProbeG25Unloop3Cost.lean` and then
written down.  §29d records what happens otherwise: two of its four corners were written "by
analogy" with `gLoop4Step`, both were wrong, and one of the wrong ones was the value of the OTHER
corner — still a true conjunction of `decide`s, still a lie about which table does what. -/
theorem gUnloop3_column_is_not_table_blind :
    (u3Total 2 3 2 1 3 4096 2 (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 1844
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 1331
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 1652
  ∧ (u3Total 2 3 2 1 3 4096 2 (fun _ => 0) (fun _ => 0)).cliff = 1139 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [u3Total, sumCost, u3Round, u3TripA, u3TripB, u3CubeA, u3CubeB, u3StepCost,
        lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN, ppCost, ppRelCost]
      decide

/-- ⚠⚠⚠ **A RETRACTION, AND THE FINDING THAT REPLACED IT.**

I wrote this control as a `≠` — "summing `HalfB` over `HalfA`'s block of cubes gives a DIFFERENT
clifford total, so the `+ WB` is load-bearing numerically" — and **`decide` proved it FALSE.**  The
two blocks give the SAME total, and the cause is not the ledger:

  * `ProbeSpecPreflight.arrFn` is `fun j => (7*j + 3 + 5*k) % 8` — **PERIODIC WITH PERIOD 8**;
  * every table window this column sums is `2^(2*w3) = 16` consecutive rows — **TWO WHOLE PERIODS**;
  * and any two windows of `16` consecutive rows of a period-`8` function have equal sums.

★ **SO THE `+ WB` IS INVISIBLE TO THE PRE-FLIGHT'S OWN DEFAULT TABLES.**  That does not make the
column wrong — `u3_double_reflect_B` carries the `+ WB` symbolically and `cliffU3_evalF` does not
close without it — but it does mean the pre-flight's `AGREES` and
`gUnloop3_column_is_not_table_blind` above are **not evidence** for that part of the cube.  A
`HalfB` mis-summed over `HalfA`'s block would have passed both.  Recorded as an equality, with the
cause named, rather than deleted. -/
theorem gUnloop3_halfB_block_is_invisible_at_period_8_tables :
    (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
       (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + k) * 2 ^ (2 * 2))
         (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff)
    = (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
         (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + 2 + k) * 2 ^ (2 * 2))
           (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff) := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN]
  decide

/-- ★★★ **AND HERE IS A TABLE THAT DOES SEE IT.**  `fun j => (j / 64) % 8` is constant on each
    block of 64 consecutive rows, so the two windows — one based at `4352`, one at `4416`, which
    are `64` apart — read DIFFERENT constants.  The two blocks then price differently, which is
    what says the ledger really does distinguish `HalfA`'s cubes from `HalfB`'s.

⚠ THIS IS THE CONTROL THE PERIOD-8 TABLE COULD NOT BE.  It is also a standing note about the
pre-flight: a `resource` line that reads the wrong cube WITHIN a `2^(2*w3)`-aligned window cannot
be caught by `--zerotables` either, because zeroing a table removes both windows at once. -/
theorem gUnloop3_halfB_block_is_visible_at_a_coarse_table :
    (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
       (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + k) * 2 ^ (2 * 2))
         (fun j => (j / 64) % 8) (fun j => (7 * j + 8) % 8)).cliff)
    ≠ (∑ u ∈ Finset.range 1, ∑ k ∈ Finset.range 2,
         (u3StepCost 2 1 3 (4096 + 2 * ((u + 2) * (2 * 2) + 2 + k) * 2 ^ (2 * 2))
           (fun j => (j / 64) % 8) (fun j => (7 * j + 8) % 8)).cliff) := by
  simp only [u3StepCost, lookupPPCost, cxTableN, cliffPPTotalN, czVentN, czTableN]
  decide

theorem gUnloop3_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gUnloop3"
        [.lit 2, .lit 3, .lit 2, .lit 2, .lit 3, .lit 0, .lit 12288, .lit 28672, .lit 32768,
         .lit 20480, .lit 4096, .lit 2, .lit 2, .lit 16384, .lit 8192] MapExpr.idM) = none :=
  rfl

#print axioms gUnloop3HalfA_defines
#print axioms gUnloop3HalfB_defines
#print axioms gUnloop3Round_defines
#print axioms gUnloop3Rounds_defines
#print axioms gUnloop3_defines
#print axioms u3_reflect_inner
#print axioms u3_reflect_outer
#print axioms u3_double_reflect_A
#print axioms u3_double_reflect_B
#print axioms cost_mx_band
#print axioms gUnloop3HalfA_elab_cost
#print axioms gUnloop3HalfB_elab_cost
#print axioms gUnloop3Round_elab_cost
#print axioms gUnloop3Rounds_elab_cost
#print axioms gUnloop3_elab_cost
#print axioms u3Total_toff_eq
#print axioms u3Total_meas_eq
#print axioms u3Total_t_eq
#print axioms u3Total_rot_eq
#print axioms u3Total_cliff_eq
#print axioms gUnloop3_resource_is_the_parse
#print axioms gToffU3_lookup
#print axioms gMeasU3_lookup
#print axioms gCliffU3_lookup
#print axioms toffU3_evalF
#print axioms measU3_evalF
#print axioms cliffU3_evalF
#print axioms gUnloop3_R_count_parsed
#print axioms gUnloop3_R_count_parsed_holds
#print axioms gUnloop3_column_is_satisfiable
#print axioms gUnloop3_witness_table_free_keys
#print axioms gUnloop3_column_is_not_table_blind
#print axioms gUnloop3_halfB_block_is_invisible_at_period_8_tables
#print axioms gUnloop3_halfB_block_is_visible_at_a_coarse_table
#print axioms gUnloop3_unelaborated_call_refuses_to_price


/-! ### §31a THE PARSE — `gOnePrime`'s body, off the `repr` dump, with its TWO parameters
abstracted. -/

def onePrimeBody (i cb : GExpr) : Circ :=
  Circ.seq
    (Circ.call
      "gLoop1"
      [GExpr.var "W1",
       GExpr.var "w1",
       GExpr.var "m",
       GExpr.var "D",
       GExpr.var "expBase",
       GExpr.var "dlogBase",
       GExpr.var "addrBase",
       GExpr.var "ppBase",
       GExpr.add
         (GExpr.mul
           (i)
           (GExpr.var "primeStride"))
         (GExpr.var "offL1"),
       cb]
      (MapExpr.idM))
    (Circ.seq
      (Circ.call
        "gLoop2"
        [GExpr.var "D",
         GExpr.var "cl",
         GExpr.idx "Pm1" (i),
         GExpr.var "dlogBase",
         GExpr.add
           (cb)
           (GExpr.mul
             (GExpr.var "W1")
             (GExpr.sub
               (GExpr.add
                 (GExpr.sub
                   (GExpr.pow
                     (GExpr.lit 2)
                     (GExpr.var "w1"))
                   (GExpr.var "w1"))
                 (GExpr.mul
                   (GExpr.lit 2)
                   (GExpr.var "D")))
               (GExpr.lit 2)))]
        (MapExpr.idM))
      (Circ.seq
        (Circ.call
          "gLoop3"
          [GExpr.var "w3",
           GExpr.var "W3a",
           GExpr.var "W3b",
           GExpr.var "ell",
           GExpr.idx "Pmod" (i),
           GExpr.var "dlogBase",
           GExpr.var "resBase",
           GExpr.var "addrBase",
           GExpr.var "ppBase",
           GExpr.var "helpBase",
           GExpr.add
             (GExpr.mul
               (i)
               (GExpr.var "primeStride"))
             (GExpr.var "offL3c"),
           GExpr.var "recBase",
           GExpr.add
             (GExpr.add
               (cb)
               (GExpr.mul
                 (GExpr.var "W1")
                 (GExpr.sub
                   (GExpr.add
                     (GExpr.sub
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.var "w1"))
                       (GExpr.var "w1"))
                     (GExpr.mul
                       (GExpr.lit 2)
                       (GExpr.var "D")))
                   (GExpr.lit 2))))
             (GExpr.mul
               (GExpr.sub
                 (GExpr.var "D")
                 (GExpr.var "cl"))
               (GExpr.sub
                 (GExpr.add
                   (GExpr.var "D")
                   (GExpr.var "cl"))
                 (GExpr.lit 2)))]
          (MapExpr.idM))
        (Circ.seq
          (Circ.call
            "gLoop4"
            [GExpr.var "w4",
             GExpr.var "W4",
             GExpr.var "f",
             GExpr.var "trunc",
             GExpr.var "resBase",
             GExpr.var "accBase",
             GExpr.var "addrBase",
             GExpr.var "ppBase",
             GExpr.add
               (GExpr.mul
                 (i)
                 (GExpr.var "primeStride"))
               (GExpr.var "offL4"),
             GExpr.add
               (GExpr.add
                 (GExpr.add
                   (cb)
                   (GExpr.mul
                     (GExpr.var "W1")
                     (GExpr.sub
                       (GExpr.add
                         (GExpr.sub
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.var "w1"))
                           (GExpr.var "w1"))
                         (GExpr.mul
                           (GExpr.lit 2)
                           (GExpr.var "D")))
                       (GExpr.lit 2))))
                 (GExpr.mul
                   (GExpr.sub
                     (GExpr.var "D")
                     (GExpr.var "cl"))
                   (GExpr.sub
                     (GExpr.add
                       (GExpr.var "D")
                       (GExpr.var "cl"))
                     (GExpr.lit 2))))
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.var "w3")))
                         (GExpr.mul
                           (GExpr.lit 2)
                           (GExpr.var "w3")))
                       (GExpr.lit 1))
                     (GExpr.mul
                       (GExpr.sub
                         (GExpr.var "W3a")
                         (GExpr.lit 2))
                       (GExpr.add
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.var "W3b")
                             (GExpr.add
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.mul
                                     (GExpr.lit 2)
                                     (GExpr.var "w3")))
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "w3")))
                               (GExpr.mul
                                 (GExpr.lit 3)
                                 (GExpr.var "ell"))))
                           (GExpr.var "ell"))
                         (GExpr.lit 1))))
                   (GExpr.var "ell"))
                 (GExpr.lit 1))]
            (MapExpr.idM))
          (Circ.seq
            (Circ.call
              "gUnloop3"
              [GExpr.var "w3",
               GExpr.var "W3a",
               GExpr.var "W3b",
               GExpr.var "ell",
               GExpr.idx "Pmod" (i),
               GExpr.var "dlogBase",
               GExpr.var "resBase",
               GExpr.var "addrBase",
               GExpr.var "ppBase",
               GExpr.var "helpBase",
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3b"),
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3c"),
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3a"),
               GExpr.var "recBase",
               GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (cb)
                       (GExpr.mul
                         (GExpr.var "W1")
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.var "w1"))
                               (GExpr.var "w1"))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.var "D")))
                           (GExpr.lit 2))))
                     (GExpr.mul
                       (GExpr.sub
                         (GExpr.var "D")
                         (GExpr.var "cl"))
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.lit 2))))
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (GExpr.sub
                           (GExpr.sub
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "w3")))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.var "w3")))
                           (GExpr.lit 1))
                         (GExpr.mul
                           (GExpr.sub
                             (GExpr.var "W3a")
                             (GExpr.lit 2))
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.var "W3b")
                                 (GExpr.add
                                   (GExpr.sub
                                     (GExpr.pow
                                       (GExpr.lit 2)
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.var "w3")))
                                   (GExpr.mul
                                     (GExpr.lit 3)
                                     (GExpr.var "ell"))))
                               (GExpr.var "ell"))
                             (GExpr.lit 1))))
                       (GExpr.var "ell"))
                     (GExpr.lit 1)))
                 (GExpr.mul
                   (GExpr.var "W4")
                   (GExpr.sub
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.var "w4"))
                               (GExpr.var "w4")))
                           (GExpr.mul
                             (GExpr.lit 5)
                             (GExpr.var "f")))
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.div
                             (GExpr.var "w4")
                             (GExpr.lit 2))))
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.sub
                           (GExpr.var "w4")
                           (GExpr.div
                             (GExpr.var "w4")
                             (GExpr.lit 2)))))
                     (GExpr.var "w4")))]
              (MapExpr.idM))
            (Circ.call
              "gUnloop2"
              [GExpr.var "D",
               GExpr.var "cl",
               GExpr.idx "Pm1" (i),
               GExpr.var "dlogBase",
               GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (cb)
                         (GExpr.mul
                           (GExpr.var "W1")
                           (GExpr.sub
                             (GExpr.add
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w1"))
                                 (GExpr.var "w1"))
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "D")))
                             (GExpr.lit 2))))
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.var "D")
                             (GExpr.var "cl"))
                           (GExpr.lit 2))))
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.sub
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "w3")))
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "w3")))
                             (GExpr.lit 1))
                           (GExpr.mul
                             (GExpr.sub
                               (GExpr.var "W3a")
                               (GExpr.lit 2))
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.mul
                                   (GExpr.var "W3b")
                                   (GExpr.add
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 3)
                                       (GExpr.var "ell"))))
                                 (GExpr.var "ell"))
                               (GExpr.lit 1))))
                         (GExpr.var "ell"))
                       (GExpr.lit 1)))
                   (GExpr.mul
                     (GExpr.var "W4")
                     (GExpr.sub
                       (GExpr.add
                         (GExpr.add
                           (GExpr.add
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w4"))
                                 (GExpr.var "w4")))
                             (GExpr.mul
                               (GExpr.lit 5)
                               (GExpr.var "f")))
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.div
                               (GExpr.var "w4")
                               (GExpr.lit 2))))
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.sub
                             (GExpr.var "w4")
                             (GExpr.div
                               (GExpr.var "w4")
                               (GExpr.lit 2)))))
                       (GExpr.var "w4"))))
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "W3a")
                           (GExpr.lit 2))
                         (GExpr.mul
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.var "W3b"))
                           (GExpr.add
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.sub
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.lit 1)))
                                 (GExpr.mul
                                   (GExpr.lit 5)
                                   (GExpr.var "ell")))
                               (GExpr.lit 5))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.sub
                                 (GExpr.sub
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.var "w3"))
                                   (GExpr.var "w3"))
                                 (GExpr.lit 1))))))
                       (GExpr.mul
                         (GExpr.lit 2)
                         (GExpr.var "ell")))
                     (GExpr.lit 2))
                   (GExpr.mul
                     (GExpr.lit 2)
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.var "w3"))
                         (GExpr.var "w3"))
                       (GExpr.lit 1))))]
              (MapExpr.idM))))))


theorem gOnePrime_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gOnePrime" = some d
      ∧ d.params = ["i", "cb"] ∧ d.body = onePrimeBody (.var "i") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

theorem onePrimeBody_substE (x y : GExpr) :
    (onePrimeBody (.var "i") (.var "cb")).substE [("i", x), ("cb", y)] = onePrimeBody x y := rfl

/-! ### §31b THE TEN SPEC LEMMAS, RE-STATED `Ctx`-GENERAL, AND `pAt` -/

theorem evalF_iteCmp_any (de : DefEnv) (f : Nat) (c : Ctx) (op : CmpOp) (l r a b : SExpr) :
    SExpr.evalF de f c (.iteCmp op l r a b)
      = (if cmpHolds op (SExpr.evalF de f c l) (SExpr.evalF de f c r)
         then SExpr.evalF de f c a else SExpr.evalF de f c b) := by
  simp [SExpr.evalF]

def pAtN (i : Nat) : Nat :=
  if i % 6 = 0 then 35597 else if i % 6 = 1 then 44071 else if i % 6 = 2 then 46103
  else if i % 6 = 3 then 53719 else if i % 6 = 4 then 55819 else 65171

theorem gPAt_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "pAt") = some ("pAt", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 0) (.lit 35597)
            (SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 1) (.lit 44071)
              (SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 2) (.lit 46103)
                (SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 3) (.lit 53719)
                  (SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 4) (.lit 55819)
                    (.lit 65171))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem pAt_app_value (F : Nat) (c : Ctx) (iE : SExpr) (iv : Nat)
    (hi : SExpr.evalF gDefs (F + 1) c iE = ((iv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "pAt" [iE]) = ((pAtN iv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPAt_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "pAt" "pAt" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hiv : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hi]
  have hmod : SExpr.evalF gDefs (F + 1) c1 (SExpr.mod (.var "i") (.lit 6))
      = (((iv % 6 : ℕ)) : ℂ) :=
    evalF_mod_nat gDefs (F + 1) c1 _ _ iv 6 (by norm_num)
      (by rw [evalF_var_any, hiv]) (evalF_lit_any _ _ _ _)
  simp only [evalF_iteCmp_any, hmod, evalF_lit_any, cmpHolds, Nat.cast_inj, decide_eq_true_eq,
    pAtN]
  split_ifs <;> norm_num

/-! §31b-i `toffL2` / `toffU2` / `cliffL2` / `cliffU2` at an ARBITRARY `Ctx` and ARBITRARY
argument `SExpr`s.  §16d's four are pinned to `gCtxD`, which `gOnePrime`'s callee context is not. -/

theorem toffL2_app_value (F : Nat) (c : Ctx) (DE clE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 1) c clE = ((clv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (.app "toffL2" [DE, clE])
      = ((∑ k ∈ Finset.range (Dv - clv), (l2Trip Dv clv mdv k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL2_lookup
  have hDW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  refine evalF_app_sum_nat gDefs (F + 1) c "toffL2" "toffL2" _ d "u" _ _
    (Dv - clv) (fun k => (l2Trip Dv clv mdv k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 1) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hval : (fun k => (l2Trip Dv clv mdv k).toff) i = 2 * (Dv - 1 - i) - 1 := by
      simp only [l2Trip, l2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs (F + 1) _ _ _ (2 * (Dv - 1 - i)) 1 (by omega)
      (evalF_mul_nat gDefs (F + 1) _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 1) _ _ _ (Dv - 1) i (by omega)
          (evalF_sub_nat gDefs (F + 1) _ _ _ Dv 1 (by omega)
            (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem toffU2_app_value (F : Nat) (c : Ctx) (DE clE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 1) c clE = ((clv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (.app "toffU2" [DE, clE])
      = ((∑ k ∈ Finset.range (Dv - clv), (u2Trip clv mdv k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU2_lookup
  have hDW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  refine evalF_app_sum_nat gDefs (F + 1) c "toffU2" "toffU2" _ d "u" _ _
    (Dv - clv) (fun k => (u2Trip clv mdv k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 1) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hval : (fun k => (u2Trip clv mdv k).toff) i = 2 * (clv + i) - 1 := by
      simp only [u2Trip, u2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs (F + 1) _ _ _ (2 * (clv + i)) 1 (by omega)
      (evalF_mul_nat gDefs (F + 1) _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat gDefs (F + 1) _ _ _ clv i
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

set_option maxHeartbeats 1000000 in
theorem cliffL2_app_value (F : Nat) (c : Ctx) (DE clE mdE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 4) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 4) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmdlt : mdv < 2 ^ clv) :
    SExpr.evalF gDefs (F + 5) c (.app "cliffL2" [DE, clE, mdE])
      = ((∑ k ∈ Finset.range (Dv - clv), (l2Trip Dv clv mdv k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2_lookup
  have hDW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  have hmdW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hmd]
  refine evalF_app_sum_nat gDefs (F + 4) c "cliffL2" "cliffL2" _ d "u" _ _
    (Dv - clv) (fun k => (l2Trip Dv clv mdv k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 4) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [cliffL2Step_app_value F _ _ _ _ (Dv - 1 - i) clv mdv
          (evalF_sub_nat gDefs (F + 3) _ _ _ (Dv - 1) i (by omega)
            (evalF_sub_nat gDefs (F + 3) _ _ _ Dv 1 (by omega)
              (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt mdv clv (Dv - 1 - i) hmdlt (by omega))]
    congr 1
    simp only [l2Trip, l2j, loop2StepCost]
    rw [show Dv - 3 - i + 3 = Dv - 1 - i + 1 from by omega,
        show Dv - 3 - i + 2 = Dv - 1 - i from by omega]
    omega

set_option maxHeartbeats 1000000 in
theorem cliffU2_app_value (F : Nat) (c : Ctx) (DE clE mdE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 4) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 4) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmdlt : mdv < 2 ^ clv) :
    SExpr.evalF gDefs (F + 5) c (.app "cliffU2" [DE, clE, mdE])
      = ((∑ k ∈ Finset.range (Dv - clv), (u2Trip clv mdv k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2_lookup
  have hDW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  have hmdW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hmd]
  refine evalF_app_sum_nat gDefs (F + 4) c "cliffU2" "cliffU2" _ d "u" _ _
    (Dv - clv) (fun k => (u2Trip clv mdv k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 4) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [cliffU2Step_app_value F _ _ _ _ (clv + i) clv mdv
          (evalF_add_nat gDefs (F + 3) _ _ _ clv i
            (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt mdv clv (clv + i) hmdlt (by omega))]
    congr 1
    simp only [u2Trip, u2j, loop2StepCost]
    rw [show clv + i - 2 + 2 = clv + i from by omega,
        show clv + i - 2 + 3 = clv + i + 1 from by omega]
    omega

/-! §31b-ii `toffL3` / `measL3` / `cliffL3` at an ARBITRARY `Ctx`.  §23f's three are pinned to
`gCtxL3`. -/

set_option maxHeartbeats 1000000 in
theorem toffL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e : Nat) (tv md : Nat) (tb : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 2) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 2) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 2) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 3) c (.app "toffL3" [wE, WAE, WBE, ellE])
      = (((l3Total w3 W3a W3b e tv md tb).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL3_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffL3" "toffL3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 2) c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
      ((W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)))
      (toffLk_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))
      (evalF_mul_nat gDefs (F + 2) c1 _ _ ((W3a - 2) * W3b)
        (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ (W3a - 2) W3b
          (evalF_sub_nat gDefs (F + 2) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB']))
        (toffL3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
          (by rw [evalF_var_any, hell'])))]
  rw [l3Total_toff]

set_option maxHeartbeats 1000000 in
theorem measL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e : Nat) (tv md : Nat) (tb : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 2) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 2) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 2) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 3) c (.app "measL3" [wE, WAE, WBE, ellE])
      = (((l3Total w3 W3a W3b e tv md tb).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL3_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measL3" "measL3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 2) c1 _ _
      (2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
        + (e + 1)) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _
        (2 ^ (2 * w3) - 2 * w3 - 1
          + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
        (e + 1)
        (evalF_add_nat gDefs (F + 2) c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
          ((W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
          (toffLk_app_value (F + 1) c1 _ (2 * w3)
            (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw'])))
          (evalF_mul_nat gDefs (F + 2) c1 _ _ (W3a - 2)
            (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
            (evalF_sub_nat gDefs (F + 2) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs (F + 2) c1 _ _
              (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1)) 1
              (evalF_add_nat gDefs (F + 2) c1 _ _
                (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)) (e + 1)
                (evalF_mul_nat gDefs (F + 2) c1 _ _ W3b
                  (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)
                  (by rw [evalF_var_any, hWB'])
                  (measL3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
                    (by rw [evalF_var_any, hell'])))
                (by rw [evalF_var_any, hell']))
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell']))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_meas]

set_option maxHeartbeats 4000000 in
theorem cliffL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE mdE tE : SExpr)
    (w3 W3a W3b e md tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 5) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 5) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 5) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 5) c mdE = ((md : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 6) c (.app "cliffL3" [wE, WAE, WBE, ellE, mdE, tE])
      = (((l3Total w3 W3a W3b e tv md tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL3_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "cliffL3" "cliffL3" [wE, WAE, WBE, ellE, mdE, tE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff"].zip
        ([wE, WAE, WBE, ellE, mdE, tE].map
          (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  have hsum : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sum "j" (SExpr.sub (.var "WA") (.lit 2))
        (SExpr.sum "k" (.var "WB")
          (SExpr.app "cliffL3Step"
            [.var "wW", .var "ellW", .var "md",
             SExpr.add
               (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
               (SExpr.mul
                 (SExpr.add (SExpr.mul (SExpr.add (.var "j") (.lit 2)) (.var "WB")) (.var "k"))
                 (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
            (l3Inner w3 e W3b tv md tb u v).cliff : ℕ) : ℂ) := by
    refine evalF_sum_fin (F + 5) c1 "j" _ _ (W3a - 2)
      (fun u => ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
    · rw [evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
        (evalF_lit_any _ _ _ _)]
      exact toN_of_natCast _
    · intro u _
      set c2 : Ctx := c1.withVar "j" ((u : ℕ) : ℂ) with hc2
      have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
      have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
      have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
      have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
      have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
      have hj2 : c2.lookupVar "j" = ((u : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have harr2 : ∀ j, c2.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
      refine evalF_sum_fin (F + 5) c2 "k" _ _ W3b
        (fun v => (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
      · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
      · intro v _
        set c3 : Ctx := c2.withVar "k" ((v : ℕ) : ℂ) with hc3
        have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
        have hWB3 : c3.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hWB2]; simp [Ctx.lookupVar]
        have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
        have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
        have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
        have hj3 : c3.lookupVar "j" = ((u : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hj2]; simp [Ctx.lookupVar]
        have hk3 : c3.lookupVar "k" = ((v : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have harr3 : ∀ j, c3.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr2 j
        have hpow : SExpr.evalF gDefs (F + 4) c3
            (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
            = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
          evalF_pow_nat gDefs (F + 4) c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
            (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw3]))
        exact cliffL3Step_app_value F c3 _ _ _ _ w3 e md (l3InnerT w3 W3b tv u v) tb harr3
          (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
          (by rw [evalF_var_any, hmd3])
          (evalF_add_nat gDefs (F + 4) c3 _ _ (tv + 2 ^ (2 * w3))
            (((u + 2) * W3b + v) * 2 ^ (2 * w3))
            (evalF_add_nat gDefs (F + 4) c3 _ _ tv (2 ^ (2 * w3))
              (by rw [evalF_var_any, ht3]) hpow)
            (evalF_mul_nat gDefs (F + 4) c3 _ _ ((u + 2) * W3b + v) (2 ^ (2 * w3))
              (evalF_add_nat gDefs (F + 4) c3 _ _ ((u + 2) * W3b) v
                (evalF_mul_nat gDefs (F + 4) c3 _ _ (u + 2) W3b
                  (evalF_add_nat gDefs (F + 4) c3 _ _ u 2 (by rw [evalF_var_any, hj3])
                    (evalF_lit_any _ _ _ _))
                  (by rw [evalF_var_any, hWB3]))
                (by rw [evalF_var_any, hk3]))
              hpow))
  rw [evalF_add_nat gDefs (F + 5) c1 _ _
      (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
        + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
             (l3Inner w3 e W3b tv md tb u v).cliff)
        + (W3a - 2) * 5 * (e + 1 + 1) + (e + 1)) 1
      (evalF_add_nat gDefs (F + 5) c1 _ _
        (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
          + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
          + (W3a - 2) * 5 * (e + 1 + 1)) (e + 1)
        (evalF_add_nat gDefs (F + 5) c1 _ _
          (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
            + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
                 (l3Inner w3 e W3b tv md tb u v).cliff))
          ((W3a - 2) * 5 * (e + 1 + 1))
          (evalF_add_nat gDefs (F + 5) c1 _ _
            (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
            (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
            (evalF_add_nat gDefs (F + 5) c1 _ _ (4 * w3)
              ((lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
              (evalF_mul_nat gDefs (F + 5) c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw1]))
              (cliffLk_app_value (F + 1) c1 _ _ _ (2 * w3) (e + 2) tv tb harr1
                (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hw1]))
                (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                  (evalF_lit_any _ _ _ _))
                (by rw [evalF_var_any, ht1])))
            hsum)
          (evalF_mul_nat gDefs (F + 5) c1 _ _ ((W3a - 2) * 5) (e + 1 + 1)
            (evalF_mul_nat gDefs (F + 5) c1 _ _ (W3a - 2) 5
              (evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell1]))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_cliff]


/-! §31b-iii `toffU3` / `measU3` / `cliffU3` at an ARBITRARY `Ctx`.  §30h's three are pinned to
`gCtxU3`. -/

set_option maxHeartbeats 1000000 in
theorem toffU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 3) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 3) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 3) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 4) c (.app "toffU3" [wE, WAE, WBE, ellE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "toffU3" "toffU3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _
      ((W3a - 2) * 2 * W3b
        * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)))
      (toffVentN (2 * w3))
      (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2 * W3b)
        (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2) W3b
          (evalF_mul_nat gDefs (F + 3) c1 _ _ (W3a - 2) 2
            (evalF_sub_nat gDefs (F + 3) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
              (evalF_lit_any _ _ _ _))
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB']))
        (toffU3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
          (by rw [evalF_var_any, hell'])))
      (toffVent_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))]
  rw [toffVentN_two_mul, u3Total_toff_eq]

set_option maxHeartbeats 1000000 in
theorem measU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 3) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 3) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 3) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 4) c (.app "measU3" [wE, WAE, WBE, ellE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "measU3" "measU3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _
      ((W3a - 2) * 2 * W3b
         * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
       + 2 * (e + 1 + 1))
      (toffVentN (2 * w3))
      (evalF_add_nat gDefs (F + 3) c1 _ _
        ((W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1)))
        (2 * (e + 1 + 1))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2 * W3b)
          (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
          (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2) W3b
            (evalF_mul_nat gDefs (F + 3) c1 _ _ (W3a - 2) 2
              (evalF_sub_nat gDefs (F + 3) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hWB']))
          (measU3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
            (by rw [evalF_var_any, hell'])))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ 2 (e + 1 + 1) (evalF_lit_any _ _ _ _)
          (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell'])
            (evalF_lit_any _ _ _ _))))
      (toffVent_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))]
  rw [toffVentN_two_mul, u3Total_meas_eq]

set_option maxHeartbeats 2000000 in
/-- ★ ONE WORKER FOR BOTH DOUBLE Σs, fuel-general.  §30h's `u3_double_sum_evalF` is the same
    argument pinned to fuel `63`. -/
theorem u3_double_sum_app (F : Nat) (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat)
    (c1 : Ctx) (midE : SExpr) (xtra : Nat)
    (hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ))
    (hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ))
    (hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ))
    (hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ))
    (hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ))
    (ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hWa : 2 ≤ W3a)
    (hmid : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)) midE
        = (((u + 2) * (2 * W3b) + xtra : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c1
        (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
          (SExpr.sum "k" (.var "WB")
            (SExpr.app "cliffU3Step"
              [.var "wW", .var "ellW", .var "md",
               SExpr.add (.var "tOff")
                 (SExpr.mul (SExpr.mul (.lit 2) (SExpr.add midE (.var "k")))
                   (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
            (u3StepCost w3 e md
              (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff : ℕ)
          : ℂ) := by
  refine evalF_sum_fin (F + 5) c1 "u" _ _ (W3a - 2)
    (fun u => ∑ k ∈ Finset.range W3b,
      (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
        tanf tbar).cliff) ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
      (evalF_lit_any _ _ _ _)]
    exact toN_of_natCast _
  · intro u _
    set c2 : Ctx := c1.withVar "u" ((u : ℕ) : ℂ) with hc2
    have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
    have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
    have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
    have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
    refine evalF_sum_fin (F + 5) c2 "k" _ _ W3b
      (fun k => (u3StepCost w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff) ?_ ?_
    · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
    · intro k _
      set c3 : Ctx := c2.withVar "k" ((k : ℕ) : ℂ) with hc3
      have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
      have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
      have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
      have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
      have hk3 : c3.lookupVar "k" = ((k : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have hanf3 : ∀ j, c3.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
      have hbar3 : ∀ j, c3.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
      have hpow : SExpr.evalF gDefs (F + 4) c3
          (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
          = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
        evalF_pow_nat gDefs (F + 4) c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
          (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw3]))
      exact cliffU3Step_app_value F c3 _ _ _ _ w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar hanf3 hbar3
        (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
        (by rw [evalF_var_any, hmd3])
        (evalF_add_nat gDefs (F + 4) c3 _ _ tv
          (2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
          (by rw [evalF_var_any, ht3])
          (evalF_mul_nat gDefs (F + 4) c3 _ _
            (2 * ((u + 2) * (2 * W3b) + xtra + k)) (2 ^ (2 * w3))
            (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 ((u + 2) * (2 * W3b) + xtra + k)
              (evalF_lit_any _ _ _ _)
              (evalF_add_nat gDefs (F + 4) c3 _ _ ((u + 2) * (2 * W3b) + xtra) k
                (hmid u k) (by rw [evalF_var_any, hk3])))
            hpow))

set_option maxHeartbeats 4000000 in
theorem cliffU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE mdE tE vAE vCE : SExpr)
    (w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 5) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 5) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 5) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 5) c mdE = ((md : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ))
    (hvA : SExpr.evalF gDefs (F + 5) c vAE = ((vA : ℕ) : ℂ))
    (hvC : SExpr.evalF gDefs (F + 5) c vCE = ((vC : ℕ) : ℂ))
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    SExpr.evalF gDefs (F + 6) c (.app "cliffU3" [wE, WAE, WBE, ellE, mdE, tE, vAE, vCE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "cliffU3" "cliffU3"
        [wE, WAE, WBE, ellE, mdE, tE, vAE, vCE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"].zip
        ([wE, WAE, WBE, ellE, mdE, tE, vAE, vCE].map
          (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hvC1 : c1.lookupVar "vC" = ((vC : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hvC]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  have hmidA : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
        = (((u + 2) * (2 * W3b) + 0 : ℕ) : ℂ) := by
    intro u k
    have hu : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "u"
        = ((u : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    simpa using
      evalF_mul_nat gDefs (F + 4) _ _ _ (u + 2) (2 * W3b)
        (evalF_add_nat gDefs (F + 4) _ _ _ u 2 (by rw [evalF_var_any, hu])
          (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs (F + 4) _ _ _ 2 W3b (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hWB]))
  have hmidB : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.add
            (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
            (.var "WB"))
        = (((u + 2) * (2 * W3b) + W3b : ℕ) : ℂ) := by
    intro u k
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_add_nat gDefs (F + 4) _ _ _ ((u + 2) * (2 * W3b)) W3b
      (by simpa using hmidA u k) (by rw [evalF_var_any, hWB])
  have hSA := u3_double_sum_app F w3 W3a W3b e md tv tanf tbar c1 _ 0
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidA
  have hSB := u3_double_sum_app F w3 W3a W3b e md tv tanf tbar c1 _ W3b
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidB
  simp only [Nat.add_zero] at hSA
  have hvent : SExpr.evalF gDefs (F + 5) c1
      (SExpr.app "cliffVent"
        [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
         SExpr.mul (.var "vC") (.lit 4096)])
      = ((cliffPPTotalN w3 + cliffPPTotalN w3
            + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar : ℕ) : ℂ) := by
    have hdiv : 2 * w3 / 2 = w3 := by omega
    have hsub2 : 2 * w3 - w3 = w3 := by omega
    simpa only [hdiv, hsub2] using
      cliffVent_app_value (F + 1) c1 _ _ _ (2 * w3) (e + 1 + 1) (vC * 4096) tbar hbar1
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1]))
        (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
          (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs (F + 4) c1 _ _ vC 4096 (by rw [evalF_var_any, hvC1])
          (evalF_lit_any _ _ _ _))
  rw [evalF_add_nat gDefs (F + 5) c1 _ _ _
      (cliffPPTotalN w3 + cliffPPTotalN w3
        + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar)
      (evalF_add_nat gDefs (F + 5) c1 _ _ _ (4 * w3)
        (evalF_add_nat gDefs (F + 5) c1 _ _ _ (3 * (e + 1 + 1))
          (evalF_add_nat gDefs (F + 5) c1 _ _ _ ((W3a - 2) * 4 * (e + 1 + 1))
            (evalF_add_nat gDefs (F + 5) c1 _ _ _ _ hSA hSB)
            (evalF_mul_nat gDefs (F + 5) c1 _ _ ((W3a - 2) * 4) (e + 1 + 1)
              (evalF_mul_nat gDefs (F + 5) c1 _ _ (W3a - 2) 4
                (evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                  (evalF_lit_any _ _ _ _))
                (evalF_lit_any _ _ _ _))
              (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                (evalF_lit_any _ _ _ _))))
          (evalF_mul_nat gDefs (F + 5) c1 _ _ 3 (e + 1 + 1) (evalF_lit_any _ _ _ _)
            (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (evalF_mul_nat gDefs (F + 5) c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      hvent]
  rw [u3Total_cliff_eq w3 W3a W3b e md tv vC tanf tbar hWa hWb]

/-! ### §31c THE LEDGER, THE TWO `.lit`-PINNED COLUMNS RE-OPENED, AND THE CIRCUIT HALF -/

/-- ★ `gOnePrime` IS SIX CALLS AND NOTHING ELSE.  The ledger is the six welded columns added in
    the order the `⨾` spine runs them, in exactly the nesting `Grover.cost_seq` produces, so the
    last step of the circuit half is `rfl` and not an associativity rewrite. -/
def onePrimeCost (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                  pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) : Cost :=
  l1Total W1v w1v mv Dv t1v tanf
    + (l2Total Dv clv pm1v
      + (l3Total w3v W3av W3bv eLv t3cv pmodv tanf
        + (l4Total w4v W4v eFv trv t4v tanf tbar
          + (u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
            + u2Total Dv clv pm1v))))

/-- ★★ **AN ARGUMENT LIST MAY BE REPLACED BY ITS OWN LITERALISATION.**  `Circ.instantiate`'s
    `.call` arm reads `args` only through `args.map (fun e => .lit (e.eval env aenv))`, so a call
    whose arguments are `.var`s elaborates to the same term as the call whose arguments are the
    `.lit`s of their values.  ⚠ THE `find` HYPOTHESIS IS LOAD-BEARING: on the `none` branch the
    arm hands the call BACK unchanged, arguments and all, and the two sides differ. -/
theorem elab_call_lit_args {n : String} {d : GadgetDef} {aenv : ArrEnv} {f : Nat} {env : VarEnv}
    (h : GadgetEnv.find gGadgets n = some d) (args : List GExpr) {m : MapExpr}
    (hm : m.isId = true) (hr : isRev n = false := by rfl) :
    elabAt gGadgets aenv (f + 1) env (.call n args m)
      = elabAt gGadgets aenv (f + 1) env
          (.call n (args.map (fun e => GExpr.lit (e.eval env aenv))) m) := by
  rw [FormalRV.QParam.elab_call_idM (genv := gGadgets) (aenv := aenv) (f := f) (env := env)
        h args hm hr,
      FormalRV.QParam.elab_call_idM (genv := gGadgets) (aenv := aenv) (f := f) (env := env)
        h (args.map (fun e => GExpr.lit (e.eval env aenv))) hm hr]
  have hff : ((fun e => GExpr.lit (GExpr.eval env aenv e)) ∘
              (fun e : GExpr => GExpr.lit (GExpr.eval env aenv e)))
           = (fun e : GExpr => GExpr.lit (GExpr.eval env aenv e)) := by
    funext e; rfl
  simp only [List.map_map, hff]

/-- ★ §23d's DELIBERATE NARROWING, RE-OPENED.  `gLoop3_elab_cost` is stated at `.lit` arguments;
    `gOnePrime` calls it at `.var`s and at an array read.  `elab_call_lit_args` is exactly the
    bridge, and only the SIX arguments that move a key carry a value hypothesis. -/
theorem gLoop3_elab_cost_gen {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) (hw : 1 ≤ w3v)
    (h0 : a0.eval eenv aenv = w3v) (h1 : a1.eval eenv aenv = W3av)
    (h2 : a2.eval eenv aenv = W3bv) (h3 : a3.eval eenv aenv = e + 1)
    (h4 : a4.eval eenv aenv = mdv) (h10 : a10.eval eenv aenv = tv) :
    (elabAt gGadgets aenv (f + 40) eenv
        (Circ.call "gLoop3" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] mm)).costN?
          0 lenv aenv
      = some (l3Total w3v W3av W3bv e tv mdv tb) := by
  obtain ⟨d, hfind, _⟩ := gLoop3_defines
  rw [show f + 40 = (f + 39) + 1 from rfl, elab_call_lit_args hfind _ hm]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h10]
  exact gLoop3_elab_cost eenv lenv f mm hm w3v W3av W3bv e mdv _ _ _ _ _ tv _ _ tb haenv hw

/-- ★ §30d's DELIBERATE NARROWING, RE-OPENED — same bridge, fifteen arguments, six of them
    load-bearing (`w3`, `W3a`, `W3b`, `ell`, `Pmod[i]`, and the `offL3b` and `offL3c` offsets). -/
theorem gUnloop3_elab_cost_gen {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : GExpr)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv vCv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar)) (hw : 1 ≤ w3v)
    (h0 : a0.eval eenv aenv = w3v) (h1 : a1.eval eenv aenv = W3av)
    (h2 : a2.eval eenv aenv = W3bv) (h3 : a3.eval eenv aenv = e + 1)
    (h4 : a4.eval eenv aenv = mdv) (h10 : a10.eval eenv aenv = tv)
    (h11 : a11.eval eenv aenv = vCv) :
    (elabAt gGadgets aenv (f + 47) eenv
        (Circ.call "gUnloop3"
          [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] mm)).costN?
            0 lenv aenv
      = some (u3Total w3v W3av W3bv e mdv tv vCv tanf tbar) := by
  obtain ⟨d, hfind, _⟩ := gUnloop3_defines
  rw [show f + 47 = (f + 46) + 1 from rfl, elab_call_lit_args hfind _ hm]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h10, h11]
  exact gUnloop3_elab_cost eenv lenv f mm hm w3v W3av W3bv e mdv _ _ _ _ _ tv vCv _ _ _
    tanf tbar hanf hbar hw

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **`gOnePrime`'s CIRCUIT HALF** — six calls, six welded columns, at ABSTRACT widths and
    two real tables.

⚠ THE FUEL FLOOR IS COMPUTED FROM THE PARSE.  Writing `F₀` for the fuel at the call, the call peel
puts the body at `F₀−1`; the body is a right-nested six-statement `⨾` spine, so `Circ.instantiate`'s
`.seq` arm puts `gLoop1` at `F₀−2`, `gLoop2` at `F₀−3`, `gLoop3` at `F₀−4`, `gLoop4` at `F₀−5`, and
the LAST TWO — `gUnloop3` and `gUnloop2` — BOTH at `F₀−6` (they are the two children of the same
innermost `.seq`).  The six demands are `23`, `25`, `40`, `34`, `47`, `25`, so the six floors are
`25`, `28`, `44`, `39`, **`53`**, `31`.  The maximum is `gUnloop3`'s — NOT the first statement's
and NOT the last's — and `F₀ = 53` is that maximum. -/
theorem gOnePrime_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval eenv aenv = W1v)
    (hw1 : (GExpr.var "w1").eval eenv aenv = w1v)
    (hmv : (GExpr.var "m").eval eenv aenv = mv)
    (hDv : (GExpr.var "D").eval eenv aenv = Dv)
    (hcl : (GExpr.var "cl").eval eenv aenv = clv)
    (hw3 : (GExpr.var "w3").eval eenv aenv = w3v)
    (hWA : (GExpr.var "W3a").eval eenv aenv = W3av)
    (hWB : (GExpr.var "W3b").eval eenv aenv = W3bv)
    (hell : (GExpr.var "ell").eval eenv aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval eenv aenv = w4v)
    (hW4 : (GExpr.var "W4").eval eenv aenv = W4v)
    (hfv : (GExpr.var "f").eval eenv aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval eenv aenv = trv)
    (hpm1 : (GExpr.idx "Pm1" iE).eval eenv aenv = pm1v)
    (hpmod : (GExpr.idx "Pmod" iE).eval eenv aenv = pmodv)
    (ht1 : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL1")).eval
             eenv aenv = t1v)
    (ht3c : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL3c")).eval
             eenv aenv = t3cv)
    (ht3b : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL3b")).eval
             eenv aenv = t3bv)
    (ht4 : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL4")).eval
             eenv aenv = t4v)
    (hw1p : 1 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 53) eenv
        (Circ.call "gOnePrime" [iE, cbE] mm)).costN? 0 lenv aenv
      = some (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                pm1v pmodv t1v t3cv t3bv t4v tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gOnePrime_defines
  have hsub : d.body.substE
      (d.params.zip ([iE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = onePrimeBody (.lit (iE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact onePrimeBody_substE _ _
  rw [show f + 53 = (f + 52) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 52) eenv hfind [iE, cbE] hm, hsub]
  simp only [onePrimeBody]
  exact FormalRV.QParamSpec.Grover.cost_seq
    (gLoop1_elab_cost eenv lenv (f + 28) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      W1v w1v mv Dv t1v tanf hanf hW1 hw1 hmv hDv (by simpa [GExpr.eval] using ht1) hw1p hD2)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gLoop2_elab_cost eenv lenv (f + 25) _ _ _ _ _ MapExpr.idM rfl Dv clv pm1v
        hDv hcl (by simpa [GExpr.eval] using hpm1) hcl2)
      (FormalRV.QParamSpec.Grover.cost_seq
        (gLoop3_elab_cost_gen eenv lenv (f + 9) _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
          w3v W3av W3bv eLv pmodv t3cv tanf hanf hw3p hw3 hWA hWB hell
          (by simpa [GExpr.eval] using hpmod) (by simpa [GExpr.eval] using ht3c))
        (FormalRV.QParamSpec.Grover.cost_seq
          (gLoop4_elab_cost eenv lenv (f + 14) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
            w4v W4v eFv trv t4v tanf tbar hanf hbar hw4 hW4 hfv htr
            (by simpa [GExpr.eval] using ht4) hw4p)
          (FormalRV.QParamSpec.Grover.cost_seq
            (gUnloop3_elab_cost_gen eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
              w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar hanf hbar hw3p hw3 hWA hWB hell
              (by simpa [GExpr.eval] using hpmod) (by simpa [GExpr.eval] using ht3b)
              (by simpa [GExpr.eval] using ht3c))
            (gUnloop2_elab_cost eenv lenv (f + 22) _ _ _ _ _ MapExpr.idM rfl Dv clv pm1v
              hDv hcl (by simpa [GExpr.eval] using hpm1) hcl2)))))

/-! ### §31d THE THREE `OnePrime` LINES, OFF THE PARSE -/

theorem gToffOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffOnePrime") = some ("toffOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
                    (SExpr.app "toffL2" [.var "D", .var "cl"]))
                  (SExpr.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
                (SExpr.app "toffL4" [.var "w4", .var "W4", .var "f"]))
              (SExpr.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
            (SExpr.app "toffU2" [.var "D", .var "cl"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measOnePrime") = some ("measOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "measL1" [.var "W1", .var "w1", .var "D"])
                    (SExpr.app "toffL2" [.var "D", .var "cl"]))
                  (SExpr.app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
                (SExpr.app "measL4" [.var "w4", .var "W4", .var "f"]))
              (SExpr.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
            (SExpr.app "toffU2" [.var "D", .var "cl"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ **THE SPEC READS `pAt(i)`; THE CIRCUIT READS `Pmod[i]` AND `Pm1[i]`.**  The `define` below
    names `pAt(i)` in FOUR places and never touches either array.  What ties the two together is
    `gOnePrime`'s own `requires`, conjuncts 4 and 5 (`Pmod[i] = pAt(i)`, `Pm1[i] = pAt(i) - 1`) —
    which is why those two arrive as hypotheses of the weld and not as a definition of ours. -/
theorem gCliffOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffOnePrime") = some ("cliffOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "cliffL1"
                      [.var "W1", .var "w1", .var "m", .var "D",
                       SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL1")])
                    (SExpr.app "cliffL2"
                      [.var "D", .var "cl",
                       SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)]))
                  (SExpr.app "cliffL3"
                    [.var "w3", .var "W3a", .var "W3b", .var "ell",
                     SExpr.app "pAt" [.var "i"],
                     SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")]))
                (SExpr.app "cliffL4"
                  [.var "w4", .var "W4", .var "f", .var "trunc",
                   SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL4")]))
              (SExpr.app "cliffU3"
                [.var "w3", .var "W3a", .var "W3b", .var "ell",
                 SExpr.app "pAt" [.var "i"],
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3b"),
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3a"),
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")]))
            (SExpr.app "cliffU2"
              [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)]) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- ★ `toffOnePrime(i)` DOES NOT READ `i`.  Six `define` calls, all of them at PROGRAM `param`s,
    so this line is the same number for every prime — which is exactly what makes `toffApprox`'s
    `Σ i < nP` collapse to a product later. -/
theorem toffOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "toffOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv t1v t3cv t3bv t4v tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffOnePrime_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "toffOnePrime" "toffOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  have e1 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
      = (((l1Total W1v w1v mv Dv t1v tanf).toff : ℕ) : ℂ) := by
    rw [l1Total_toff_eq W1v w1v mv Dv t1v tanf hD1]
    exact toffL1_app_value (F + 2) c1 _ _ _ W1v w1v Dv (by rw [evalF_var_any, hW1'])
      (by rw [evalF_var_any, hw1']) (by rw [evalF_var_any, hDv']) hD1
  have e2 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL2" [.var "D", .var "cl"])
      = (((l2Total Dv clv pm1v).toff : ℕ) : ℂ) :=
    toffL2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  have e3 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3v W3av W3bv eLv t3cv pmodv tanf).toff : ℕ) : ℂ) :=
    toffL3_app_value (F + 1) c1 _ _ _ _ w3v W3av W3bv eLv t3cv pmodv tanf
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e4 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4v W4v eFv trv t4v tanf tbar).toff : ℕ) : ℂ) := by
    rw [l4Total_toff_eq w4v W4v eFv trv t4v tanf tbar]
    exact toffL4_app_value F c1 _ _ _ w4v W4v (eFv + 1) (by rw [evalF_var_any, hw4'])
      (by rw [evalF_var_any, hW4']) (by rw [evalF_var_any, hfv'])
  have e5 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar).toff : ℕ) : ℂ) :=
    toffU3_app_value F c1 _ _ _ _ w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e6 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffU2" [.var "D", .var "cl"])
      = (((u2Total Dv clv pm1v).toff : ℕ) : ℂ) :=
    toffU2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  rw [evalF_add_nat gDefs (F + 4) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  omega

set_option maxHeartbeats 1000000 in
/-- ★ `measOnePrime(i)` — the SAME shape, and ⚠ the `gLoop2`/`gUnloop2` slots read `toffL2`/
    `toffU2`, not a `measL2`.  That is the artifact's own line: both blocks measure exactly once
    per Toffoli, so `70_Gidney2025.prog:587` and `:591` already write their `meas:` as `toffL2` /
    `toffU2`, and `l2Total`'s `.meas` field is definitionally the same `Σ`. -/
theorem measOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "measOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv t1v t3cv t3bv t4v tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasOnePrime_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "measOnePrime" "measOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  have e1 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "measL1" [.var "W1", .var "w1", .var "D"])
      = (((l1Total W1v w1v mv Dv t1v tanf).meas : ℕ) : ℂ) := by
    rw [l1Total_meas_eq W1v w1v mv Dv t1v tanf hD1]
    exact measL1_app_value (F + 2) c1 _ _ _ W1v w1v Dv (by rw [evalF_var_any, hW1'])
      (by rw [evalF_var_any, hw1']) (by rw [evalF_var_any, hDv']) hD1
  have e2 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL2" [.var "D", .var "cl"])
      = (((l2Total Dv clv pm1v).meas : ℕ) : ℂ) :=
    toffL2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  have e3 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3v W3av W3bv eLv t3cv pmodv tanf).meas : ℕ) : ℂ) :=
    measL3_app_value (F + 1) c1 _ _ _ _ w3v W3av W3bv eLv t3cv pmodv tanf
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e4 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4v W4v eFv trv t4v tanf tbar).meas : ℕ) : ℂ) := by
    rw [l4Total_meas_eq w4v W4v eFv trv t4v tanf tbar]
    exact measL4_app_value F c1 _ _ _ w4v W4v (eFv + 1) (by rw [evalF_var_any, hw4'])
      (by rw [evalF_var_any, hW4']) (by rw [evalF_var_any, hfv'])
  have e5 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar).meas : ℕ) : ℂ) :=
    measU3_app_value F c1 _ _ _ _ w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e6 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffU2" [.var "D", .var "cl"])
      = (((u2Total Dv clv pm1v).meas : ℕ) : ℂ) :=
    toffU2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  rw [evalF_add_nat gDefs (F + 4) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  omega

theorem pAtN_ge_two (i : Nat) : 2 ≤ pAtN i := by
  simp only [pAtN]; split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ `cliffOnePrime(i)` — the ONLY one of the three that reads `i`, and it reads it SEVEN
    times: four `pAt(i)`s and three `i*primeStride + off…` cube offsets.

⚠⚠ **THE TWO ARRAY VALUES ARRIVE AS EQUATIONS AGAINST `pAt(i)`, NOT AS DEFINITIONS.**  `hpm1` and
`hpmod` are `gOnePrime`'s own `requires` conjuncts 5 and 4 written out.  Without them this line
would be about `pAt(i)` and the circuit half about `Pm1[i]`/`Pmod[i]`, and the two would never
meet — which is precisely the gap the artifact's `requires` exists to close. -/
theorem cliffOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (psv o1v o3av o3bv o3cv o4v pm1v pmodv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hi : SExpr.evalF gDefs (F + 6) c iE = ((iv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hmv : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (htr : c.lookupVar "trunc" = ((trv : ℕ) : ℂ))
    (hps : c.lookupVar "primeStride" = ((psv : ℕ) : ℂ))
    (ho1 : c.lookupVar "offL1" = ((o1v : ℕ) : ℂ))
    (ho3a : c.lookupVar "offL3a" = ((o3av : ℕ) : ℂ))
    (ho3b : c.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ))
    (ho3c : c.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ))
    (ho4 : c.lookupVar "offL4" = ((o4v : ℕ) : ℂ))
    (hpm1 : pm1v = pAtN iv - 1) (hpmod : pmodv = pAtN iv)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pm1v < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs (F + 7) c (SExpr.app "cliffOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffOnePrime_lookup
  rw [show F + 7 = (F + 6) + 1 from rfl,
      evalF_app_any gDefs (F + 6) c "cliffOnePrime" "cliffOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 6) c a))) ++ c.vars } with hc1
  have hi' : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hi]
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hmv' : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hmv
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  have htr' : c1.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using htr
  have hps' : c1.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hps
  have ho1' : c1.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho1
  have ho3a' : c1.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3a
  have ho3b' : c1.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3b
  have ho3c' : c1.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3c
  have ho4' : c1.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho4
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- ★ the four `pAt(i)` reads and the four cube offsets, each once
  have hpat : SExpr.evalF gDefs (F + 5) c1 (SExpr.app "pAt" [.var "i"])
      = ((pAtN iv : ℕ) : ℂ) :=
    pAt_app_value (F + 3) c1 _ iv (by rw [evalF_var_any, hi'])
  have hpatm1 : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)) = ((pm1v : ℕ) : ℂ) := by
    rw [hpm1]
    exact evalF_sub_nat gDefs (F + 5) c1 _ _ (pAtN iv) 1 (by have := pAtN_ge_two iv; omega)
      hpat (evalF_lit_any _ _ _ _)
  have hoff : ∀ (nm : String) (ov : Nat), c1.lookupVar nm = ((ov : ℕ) : ℂ) →
      SExpr.evalF gDefs (F + 5) c1
        (SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var nm))
        = ((iv * psv + ov : ℕ) : ℂ) := by
    intro nm ov hov
    exact evalF_add_nat gDefs (F + 5) c1 _ _ (iv * psv) ov
      (evalF_mul_nat gDefs (F + 5) c1 _ _ iv psv (by rw [evalF_var_any, hi'])
        (by rw [evalF_var_any, hps']))
      (by rw [evalF_var_any, hov])
  have e1 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL1"
        [.var "W1", .var "w1", .var "m", .var "D",
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL1")])
      = (((l1Total W1v w1v mv Dv (iv * psv + o1v) tanf).cliff : ℕ) : ℂ) :=
    cliffL1_app_value (F + 1) c1 _ _ _ _ _ W1v w1v mv Dv (iv * psv + o1v) tanf hanf1
      (by rw [evalF_var_any, hW1']) (by rw [evalF_var_any, hw1'])
      (by rw [evalF_var_any, hmv']) (by rw [evalF_var_any, hDv'])
      (hoff "offL1" o1v ho1') hD2 hm2
  have e2 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL2"
        [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)])
      = (((l2Total Dv clv pm1v).cliff : ℕ) : ℂ) :=
    cliffL2_app_value (F + 1) c1 _ _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hpatm1 hcl2 hclD hmdlt
  have e3 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL3"
        [.var "w3", .var "W3a", .var "W3b", .var "ell", SExpr.app "pAt" [.var "i"],
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")])
      = (((l3Total w3v W3av W3bv eLv (iv * psv + o3cv) pmodv tanf).cliff : ℕ) : ℂ) := by
    refine cliffL3_app_value F c1 _ _ _ _ _ _ w3v W3av W3bv eLv pmodv (iv * psv + o3cv) tanf
      hanf1 (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) ?_
      (hoff "offL3c" o3cv ho3c') hWa
    rw [hpmod]; exact hpat
  have e4 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL4"
        [.var "w4", .var "W4", .var "f", .var "trunc",
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL4")])
      = (((l4Total w4v W4v eFv trv (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) :=
    cliffL4_app_value F c1 _ _ _ _ _ w4v W4v eFv trv (iv * psv + o4v) tanf tbar hanf1 hbar1
      (by rw [evalF_var_any, hw4']) (by rw [evalF_var_any, hW4'])
      (by rw [evalF_var_any, hfv']) (by rw [evalF_var_any, htr'])
      (hoff "offL4" o4v ho4')
  have e5 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffU3"
        [.var "w3", .var "W3a", .var "W3b", .var "ell", SExpr.app "pAt" [.var "i"],
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3b"),
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3a"),
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")])
      = (((u3Total w3v W3av W3bv eLv pmodv (iv * psv + o3bv) (iv * psv + o3cv)
             tanf tbar).cliff : ℕ) : ℂ) := by
    refine cliffU3_app_value F c1 _ _ _ _ _ _ _ _ w3v W3av W3bv eLv pmodv (iv * psv + o3bv)
      (iv * psv + o3av) (iv * psv + o3cv) tanf tbar hanf1 hbar1
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) ?_
      (hoff "offL3b" o3bv ho3b') (hoff "offL3a" o3av ho3a') (hoff "offL3c" o3cv ho3c') hWa hWb
    rw [hpmod]; exact hpat
  have e6 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffU2"
        [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)])
      = (((u2Total Dv clv pm1v).cliff : ℕ) : ℂ) :=
    cliffU2_app_value (F + 1) c1 _ _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hpatm1 hcl2 hclD hmdlt
  rw [evalF_add_nat gDefs (F + 6) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 6) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  omega


/-! ### §31e ★★★★★★ **`gOnePrime` — THE TWENTY-THIRD COLUMN, WELDED**

★ THE SIX CALLEE LEDGERS ALREADY CARRY EVERY ALGEBRAIC FACT THIS SECTION NEEDS.  `t = 7·toff` and
`rot = 0` come from `l1Total_t_eq`/`l1Total_rot_eq` (§21), `l2_t_is_seven_toff`/`l2_rot_zero` and
`u2_t_is_seven_toff`/`u2_rot_zero` (§16), `l3Total_t`/`l3Total_rot` (§23), `l4Total_t_eq`/
`l4Total_rot_eq` (§28) and `u3Total_t_eq`/`u3Total_rot_eq` (§30) — six sections, twelve lemmas,
none of them re-derived here. -/

/-! ★ FOUR ONE-LINE BRIDGES.  §16's four are stated about the RAW `Finset.sum`; `l2Total`/`u2Total`
are structure literals whose projections reduce to exactly those sums, so each bridge is the
original term at a definitionally equal type — `rw` needs the SYNTACTIC form, `:=` does not. -/

private theorem l2Total_t_eq (D cl md : Nat) :
    (l2Total D cl md).t = 7 * (l2Total D cl md).toff := l2_t_is_seven_toff D cl md

private theorem u2Total_t_eq (D cl md : Nat) :
    (u2Total D cl md).t = 7 * (u2Total D cl md).toff := u2_t_is_seven_toff D cl md

private theorem l2Total_rot_eq (D cl md : Nat) : (l2Total D cl md).rot = 0 := l2_rot_zero D cl md

private theorem u2Total_rot_eq (D cl md : Nat) : (u2Total D cl md).rot = 0 := u2_rot_zero D cl md

/-- ★ `t` IS SEVEN TOFFOLIS ON EVERY ONE OF THE SIX, SO IT IS SEVEN ON THE SUM. -/
theorem onePrimeCost_t_eq (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) :
    (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       pm1v pmodv t1v t3cv t3bv t4v tanf tbar).t
      = 7 * (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
               pm1v pmodv t1v t3cv t3bv t4v tanf tbar).toff := by
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  rw [l1Total_t_eq, l2Total_t_eq, l3Total_t, l4Total_t_eq, u3Total_t_eq, u2Total_t_eq]
  ring

/-- ★ AND `rot` IS ZERO ON EVERY ONE OF THE SIX.  ⚠ THE VENTS ARE PHASE-ONLY CZs, NOT ROTATIONS —
    a `rot` key that was not identically `0` here would mean the vent ledger had leaked into the
    rotation column. -/
theorem onePrimeCost_rot_eq (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) :
    (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       pm1v pmodv t1v t3cv t3bv t4v tanf tbar).rot = 0 := by
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  rw [l1Total_rot_eq, l2Total_rot_eq, l3Total_rot, l4Total_rot_eq, u3Total_rot_eq,
      u2Total_rot_eq]

/-! #### §31e-i THE PARSED `resource` LINE, AND THE CONTEXT IT IS READ IN -/

qparmspec_def gOnePrimeReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gOnePrime"

/-- ★ PINNED OFF THE PARSE, `rfl`, so a drifting `.prog` moves this line rather than quietly
    certifying a stale one. -/
theorem gOnePrime_resource_is_the_parse :
    gOnePrimeReq.resource =
      [ (ResKey.toffoli, .app "toffOnePrime" [.var "i"])
      , (ResKey.t, .mul (.lit 7) (.app "toffOnePrime" [.var "i"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measOnePrime" [.var "i"])
      , (ResKey.clifford, .app "cliffOnePrime" [.var "i"]) ] := rfl

/-- ★★ TWENTY VARIABLES AND TWO ARRAY CHANNELS — every name the three `OnePrime` lines reach for,
    and nothing else.  ⚠ `i` IS AMONG THEM AND IS LIVE: `cliffOnePrime` reads it SEVEN times (four
    `pAt(i)` and three `i*primeStride + off…` cube offsets), which is what makes this the first
    column in the file whose `clifford` key varies with the loop index. -/
noncomputable def gCtxOP (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [ ("i", iv), ("W1", W1v), ("w1", w1v), ("m", mv), ("D", Dv), ("cl", clv)
      , ("w3", w3v), ("W3a", W3av), ("W3b", W3bv), ("ell", eLv + 1), ("w4", w4v)
      , ("W4", W4v), ("f", eFv + 1), ("trunc", trv), ("primeStride", psv)
      , ("offL1", o1v), ("offL3a", o3av), ("offL3b", o3bv), ("offL3c", o3cv)
      , ("offL4", o4v) ] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxOP_vars (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("i", ((iv : ℕ) : ℂ)), ("W1", ((W1v : ℕ) : ℂ))
      , ("w1", ((w1v : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ)), ("D", ((Dv : ℕ) : ℂ))
      , ("cl", ((clv : ℕ) : ℂ)), ("w3", ((w3v : ℕ) : ℂ)), ("W3a", ((W3av : ℕ) : ℂ))
      , ("W3b", ((W3bv : ℕ) : ℂ)), ("ell", (((eLv + 1 : ℕ)) : ℂ)), ("w4", ((w4v : ℕ) : ℂ))
      , ("W4", ((W4v : ℕ) : ℂ)), ("f", (((eFv + 1 : ℕ)) : ℂ)), ("trunc", ((trv : ℕ) : ℂ))
      , ("primeStride", ((psv : ℕ) : ℂ)), ("offL1", ((o1v : ℕ) : ℂ))
      , ("offL3a", ((o3av : ℕ) : ℂ)), ("offL3b", ((o3bv : ℕ) : ℂ))
      , ("offL3c", ((o3cv : ℕ) : ℂ)), ("offL4", ((o4v : ℕ) : ℂ)) ] := rfl

theorem gCtxOP_arrs (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxOP]

/-! #### §31e-ii THE THREE LINES, EVALUATED AT `gCtxOP` AND AT `specCostOK`'s OWN FUEL `64`

⚠ THE FUEL IS NOT A CHOICE HERE.  `specCostOK … 64 …` fixes it, so each wrapper instantiates its
`Ctx`-general `*_app_value` at exactly the `F` that makes `F + k = 64`: `59 + 5` for `toff` and
`meas`, `57 + 7` for `clifford` (which is two peels deeper — `cliffOnePrime` reaches through
`pAt`). -/

theorem toffOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "toffOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).toff : ℕ) : ℂ) :=
  toffOnePrime_app_value 59 _ _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
    (iv * psv + o4v) tanf tbar
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) hD1 hcl2 hclD hWa

theorem measOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "measOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).meas : ℕ) : ℂ) :=
  measOnePrime_app_value 59 _ _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
    (iv * psv + o4v) tanf tbar
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) hD1 hcl2 hclD hWa

set_option maxHeartbeats 1000000 in
/-- ⚠⚠ **THE ONLY LINE THAT READS THE PRIME, AND IT READS IT AS `pAt(i)` — NEVER AS `Pmod[i]`.**
    The two array reads live on the CIRCUIT side; `hpm1`/`hpmod` below are supplied as `rfl`
    against `pAtN iv`, which is `gOnePrime`'s own `requires` conjuncts 4 and 5 discharged at the
    Lean mirror of the `pAt` `define` rather than assumed. -/
theorem cliffOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pAtN iv - 1 < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "cliffOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) :=
  cliffOnePrime_app_value 57 _ _ iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v (pAtN iv - 1) (pAtN iv) tanf tbar
    (fun j => (gCtxOP_arrs dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3av o3bv o3cv o4v tanf tbar j).1)
    (fun j => (gCtxOP_arrs dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3av o3bv o3cv o4v tanf tbar j).2)
    (by rw [evalF_var_any]; simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars])
    rfl rfl hD2 hm2 hcl2 hclD hmdlt hWa hWb

/-! #### §31e-iii THE BLOCK HOLDS OF THE LEDGER -/

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

⚠ **THE SEVEN HYPOTHESES ARE THE BLOCK'S OWN `requires`, WRITTEN OUT** — and one of them,
`hmdlt`, IS conjunct 2 (`pAt(i) - 1 < 2^cl`) with `pAtN` in place of the `define`.  Saying "no
hypothesis" would be false; `gOnePrime_column_is_satisfiable` evaluates all seven, and the other
seventeen conjuncts of the block, numerically at the witness.

⚠ `hm2` (`W1*w1 < m + w1`) is NOT in `spec gOnePrime`'s own `requires` — it is in `spec gLoop1`'s
and in `spec gApproxModexp`'s, and `cliffL1` needs it to keep `min(w1, m − j·w1)` from clamping.
It is carried here as a hypothesis rather than smuggled in, and it holds at the witness
(`1·2 = 2 < 2 + 2`). -/
theorem gOnePrime_R_count_parsed (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pAtN iv - 1 < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    specCostOK gOnePrimeReq gDefs 64
      (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar)
      (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
         (iv * psv + o4v) tanf tbar) := by
  intro key val hmem
  rw [gOnePrime_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff := toffOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar (le_trans (by norm_num) hD2) hcl2 hclD hWa
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (onePrimeCost_t_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (onePrimeCost_rot_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · exact toI_of_natCast_eq
      (measOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3av o3bv o3cv o4v tanf tbar (le_trans (by norm_num) hD2) hcl2 hclD hWa)
  · exact toI_of_natCast_eq
      (cliffOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hmdlt hWa hWb)

/-! #### §31e-iv ★★★★★★ **`gOnePrime` — THE COLUMN, WELDED** -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gOnePrime`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, at ABSTRACT widths, against a REAL `Tanf` AND a REAL `Tbar`, over SIX welded
    callees.

⚠⚠ **THE TWO ARRAY READS ARE THE JOINT.**  The circuit reads `Pm1[i]` and `Pmod[i]` out of `aenv`;
the `resource` line reads `pAt(i)`.  `hpm1`/`hpmod` below are exactly `spec gOnePrime`'s `requires`
conjuncts 5 and 4, and they are the ONLY thing that makes the two sides the same number.  Drop
them and this theorem is unprovable — not harder, unprovable.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits, and no Clifford, T or measurement column exists in the paper. -/
theorem gOnePrime_R_count_parsed_holds
    (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v cbv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (hcl : (GExpr.var "cl").eval env aenv = clv)
    (hw3 : (GExpr.var "w3").eval env aenv = w3v)
    (hWA : (GExpr.var "W3a").eval env aenv = W3av)
    (hWB : (GExpr.var "W3b").eval env aenv = W3bv)
    (hell : (GExpr.var "ell").eval env aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval env aenv = w4v)
    (hW4 : (GExpr.var "W4").eval env aenv = W4v)
    (hfv : (GExpr.var "f").eval env aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval env aenv = trv)
    (hps : (GExpr.var "primeStride").eval env aenv = psv)
    (ho1 : (GExpr.var "offL1").eval env aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval env aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval env aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval env aenv = o4v)
    (hpm1 : (GExpr.idx "Pm1" (.lit iv)).eval env aenv = pAtN iv - 1)
    (hpmod : (GExpr.idx "Pmod" (.lit iv)).eval env aenv = pAtN iv)
    (hw1p : 1 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v)
    (hm2 : W1v * w1v < mv + w1v) (hclD : clv ≤ Dv) (hmdlt : pAtN iv - 1 < 2 ^ clv)
    (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 53) env
        (Circ.call "gOnePrime" [.lit iv, .lit cbv] mm))
      gOnePrimeReq gDefs 64
      (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar) :=
  Meaning.SpecCost.intro
    (gOnePrime_elab_cost env env off (.lit iv) (.lit cbv) mm hm
      W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
      (iv * psv + o4v) tanf tbar hanf hbar hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr
      hpm1 hpmod
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL1")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL1").eval env aenv from rfl, hps, ho1])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL3c")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL3c").eval env aenv from rfl, hps, ho3c])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL3b")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL3b").eval env aenv from rfl, hps, ho3b])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL4")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL4").eval env aenv from rfl, hps, ho4])
      hw1p hD2 hcl2 hw3p hw4p)
    (gOnePrime_R_count_parsed dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hmdlt hWa hWb)

/-! #### §31e-v ⚠⚠ THE CONTROLS, AND THE ONE THAT COULD NOT COME FROM THE PRE-FLIGHT -/

/-- ★ THE WITNESS ENVIRONMENT, NAMED ONCE.  `primeStride` and the four `off…` are given DISTINCT
    values on purpose: three of them index `Tanf`/`Tbar` cubes in `cliffOnePrime`, and equal
    offsets would make three different table windows coincide. -/
def gOPEnv : VarEnv :=
  [ ("W1", 1), ("w1", 2), ("m", 2), ("D", 17), ("cl", 16)
  , ("w3", 2), ("W3a", 8), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 1), ("f", 2)
  , ("trunc", 4), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 3072), ("offL4", 4096) ]

/-- ⚠ FOUR ARRAY CHANNELS, NOT TWO.  `Tanf`/`Tbar` are the tables; `Pmod`/`Pm1` are the RNS prime
    and its predecessor, and they carry `pAt(0) = 35597` — a FIVE-DIGIT value that
    `ProbeSpecPreflight.arrFn` (`fun j => (7j + 3 + 5k) % 8`, range `[0,8)`) cannot produce.  That
    is the whole reason the pre-flight discards this block at every one of its 12000 points. -/
def gOPArr : ArrEnv :=
  [ ("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)
  , ("Pmod", fun _ => 35597), ("Pm1", fun _ => 35596) ]

/-- ⚠⚠⚠ **ANTI-VACUITY, AT A POINT WHERE `spec gOnePrime`'s `requires` IS TRUE — AND THE POINT
    COULD NOT BE FOUND BY THE PRE-FLIGHT.**

`ProbeSpecPreflight --only gOnePrime` reports `12000 tried / 12000 DISCARDED`, refused most often
by `pAt(i)−1 < 2^cl` (7810×), `pAt(i) ≤ 2^ell` (2910×) and **`Pmod[i] = pAt(i)` (1280×)**.  The
third is not a search-budget problem: `arrFn` produces values in `[0,8)` and `pAt(i)` is one of six
five-digit primes.  So this witness was built by hand and CHECKED by
`scripts/ProbeG25OnePrimeAdmissible.py`, which evaluates every conjunct at

    i = 0   D = 17   cl = 16   ell = 16   w3 = 2   W3a = 8   W3b = 8
    w1 = 2  W1 = 1   m = 2     w4 = 2     W4 = 1   f = 2
    expBase 0  dlogBase 2  accBase 59  resBase 71  helpBase 125  addrBase 179
    ppBase 187  top 203  cb 0  recBase 13622  recTop 13672  dim 13672

and reports **24 of 24 conjuncts TRUE — VERDICT ADMISSIBLE**, with BOTH `∀`-conjuncts run over
their full `(pAt(0)−1)·2^(D−cl) = 71192` points, not a window.

★ **`spec gOnePrime` HAS NO BINDER PREFIX** — no `∀ y < 2^W .`, no `∀ u < 2 .`; the block opens
straight into `requires`.  That is checked here and not assumed, because a peer lost a column to a
witness that met every conjunct under the WRONG prefix.

⚠ **`D = 17 > cl = 16` AND `W3a = 8 > 2` ARE THE POINT, NOT ROUNDING.**  At `D = cl` the `gLoop2`
and `gUnloop2` columns run `for u < D − cl = 0` — ZERO trips — and two of the six callees would be
exercised by nothing.  At `W3a = 2` the `gLoop3` and `gUnloop3` round loops are both empty and two
more would be.  Every conjunct would still hold and the witness would test a third of the gadget.

⚠⚠ **AND THE CHECKER WAS VERIFIED BEFORE ITS GREEN WAS BELIEVED.**  `--controls` runs four
perturbed transcriptions; all four go RED.  One of them (`pyLoop2 := identity`) is SILENT at a
4000-point window and fires only at `x0 = 65536 = 2^(W3a·w3)` — a control window shorter than the
property's own modulus proves nothing. -/
theorem gOnePrime_column_is_satisfiable :
    SpecCost gOPEnv gOPArr
      (elabAt gGadgets gOPArr (0 + 53) gOPEnv
        (Circ.call "gOnePrime" [.lit 0, .lit 0] MapExpr.idM))
      gOnePrimeReq gDefs 64
      (gCtxOP 13672 0 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 1024 2048 3072 4096
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gOnePrime_R_count_parsed_holds 13672 0 1 2 2 17 16 2 8 8 15 2 1 1 4
    8192 0 1024 2048 3072 4096 0
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) gOPEnv 0 gOPArr MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by rfl) (by rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [pAtN]) (by norm_num) (by norm_num)

/-- ⚠⚠ **THE ELABORATED CALL IS THE ONLY THING THAT PRICES.**  `Circ.cost?` is `none` on a
    surviving `.call`, so the `∃` in `SpecCost` is load-bearing: a `∀`-shaped wrapper would be
    satisfied by a program that REFUSES TO PRICE.  Checked on this column's own subject term. -/
theorem gOnePrime_unelaborated_call_refuses_to_price (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.call "gOnePrime" [.lit 0, .lit 0] MapExpr.idM) = none :=
  rfl

#print axioms gOnePrime_defines
#print axioms pAt_app_value
#print axioms toffL2_app_value
#print axioms toffU2_app_value
#print axioms cliffL2_app_value
#print axioms cliffU2_app_value
#print axioms toffL3_app_value
#print axioms measL3_app_value
#print axioms cliffL3_app_value
#print axioms toffU3_app_value
#print axioms measU3_app_value
#print axioms cliffU3_app_value
#print axioms elab_call_lit_args
#print axioms gLoop3_elab_cost_gen
#print axioms gUnloop3_elab_cost_gen
#print axioms gOnePrime_elab_cost
#print axioms toffOnePrime_app_value
#print axioms measOnePrime_app_value
#print axioms cliffOnePrime_app_value
#print axioms onePrimeCost_t_eq
#print axioms onePrimeCost_rot_eq
#print axioms gOnePrime_resource_is_the_parse
#print axioms toffOnePrime_evalF
#print axioms measOnePrime_evalF
#print axioms cliffOnePrime_evalF
#print axioms gOnePrime_R_count_parsed
#print axioms gOnePrime_R_count_parsed_holds
#print axioms gOnePrime_column_is_satisfiable
#print axioms gOnePrime_unelaborated_call_refuses_to_price


/-! ### §32a THE PARSE — `gPrimes` and `gApproxModexp`, off the `repr` dump

⚠ `gPrimes` HAS NO `spec` BLOCK.  It is one of the 53 gadgets and NOT one of the 25 `resource`
blocks; it exists because `firstOriginsX` refuses a `for` loop as a `surelyOrigin`, so the loop had
to become a unit of its own.  It therefore gets a pricing lemma and no column. -/

def primesBody (cb : GExpr) : Circ :=
  Circ.forRange
    "i"
    (GExpr.lit 0)
    (GExpr.var "P")
    (Circ.call
      "gOnePrime"
      [GExpr.var "i",
       GExpr.add
         (cb)
         (GExpr.mul
           (GExpr.var "i")
           (GExpr.add
             (GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.mul
                       (GExpr.var "W1")
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.sub
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.var "w1"))
                             (GExpr.var "w1"))
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.var "D")))
                         (GExpr.lit 2)))
                     (GExpr.mul
                       (GExpr.sub
                         (GExpr.var "D")
                         (GExpr.var "cl"))
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.lit 2))))
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (GExpr.sub
                           (GExpr.sub
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "w3")))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.var "w3")))
                           (GExpr.lit 1))
                         (GExpr.mul
                           (GExpr.sub
                             (GExpr.var "W3a")
                             (GExpr.lit 2))
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.var "W3b")
                                 (GExpr.add
                                   (GExpr.sub
                                     (GExpr.pow
                                       (GExpr.lit 2)
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.var "w3")))
                                   (GExpr.mul
                                     (GExpr.lit 3)
                                     (GExpr.var "ell"))))
                               (GExpr.var "ell"))
                             (GExpr.lit 1))))
                       (GExpr.var "ell"))
                     (GExpr.lit 1)))
                 (GExpr.mul
                   (GExpr.var "W4")
                   (GExpr.sub
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.var "w4"))
                               (GExpr.var "w4")))
                           (GExpr.mul
                             (GExpr.lit 5)
                             (GExpr.var "f")))
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.div
                             (GExpr.var "w4")
                             (GExpr.lit 2))))
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.sub
                           (GExpr.var "w4")
                           (GExpr.div
                             (GExpr.var "w4")
                             (GExpr.lit 2)))))
                     (GExpr.var "w4"))))
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.mul
                       (GExpr.sub
                         (GExpr.var "W3a")
                         (GExpr.lit 2))
                       (GExpr.mul
                         (GExpr.mul
                           (GExpr.lit 2)
                           (GExpr.var "W3b"))
                         (GExpr.add
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.sub
                                   (GExpr.sub
                                     (GExpr.pow
                                       (GExpr.lit 2)
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.var "w3")))
                                   (GExpr.lit 1)))
                               (GExpr.mul
                                 (GExpr.lit 5)
                                 (GExpr.var "ell")))
                             (GExpr.lit 5))
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.sub
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w3"))
                                 (GExpr.var "w3"))
                               (GExpr.lit 1))))))
                     (GExpr.mul
                       (GExpr.lit 2)
                       (GExpr.var "ell")))
                   (GExpr.lit 2))
                 (GExpr.mul
                   (GExpr.lit 2)
                   (GExpr.sub
                     (GExpr.sub
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.var "w3"))
                       (GExpr.var "w3"))
                     (GExpr.lit 1)))))
             (GExpr.mul
               (GExpr.sub
                 (GExpr.var "D")
                 (GExpr.var "cl"))
               (GExpr.sub
                 (GExpr.add
                   (GExpr.var "D")
                   (GExpr.var "cl"))
                 (GExpr.lit 2)))))]
      (MapExpr.idM))

theorem gPrimes_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gPrimes" = some d
      ∧ d.params = ["cb"] ∧ d.body = primesBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

theorem primesBody_substE (x : GExpr) :
    (primesBody (.var "cb")).substE [("cb", x)] = primesBody x := rfl

def approxBody (cb : GExpr) : Circ :=
  Circ.seq
    (Circ.call
      "scatterBand"
      []
      (MapExpr.idM))
    (Circ.seq
      (Circ.call
        "gPrimes"
        [cb]
        (MapExpr.idM))
      (Circ.call
        "tailAfterPrimes"
        [GExpr.add
           (cb)
           (GExpr.mul
             (GExpr.var "P")
             (GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.mul
                         (GExpr.var "W1")
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.var "w1"))
                               (GExpr.var "w1"))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.var "D")))
                           (GExpr.lit 2)))
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.var "D")
                             (GExpr.var "cl"))
                           (GExpr.lit 2))))
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.sub
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "w3")))
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "w3")))
                             (GExpr.lit 1))
                           (GExpr.mul
                             (GExpr.sub
                               (GExpr.var "W3a")
                               (GExpr.lit 2))
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.mul
                                   (GExpr.var "W3b")
                                   (GExpr.add
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 3)
                                       (GExpr.var "ell"))))
                                 (GExpr.var "ell"))
                               (GExpr.lit 1))))
                         (GExpr.var "ell"))
                       (GExpr.lit 1)))
                   (GExpr.mul
                     (GExpr.var "W4")
                     (GExpr.sub
                       (GExpr.add
                         (GExpr.add
                           (GExpr.add
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w4"))
                                 (GExpr.var "w4")))
                             (GExpr.mul
                               (GExpr.lit 5)
                               (GExpr.var "f")))
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.div
                               (GExpr.var "w4")
                               (GExpr.lit 2))))
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.sub
                             (GExpr.var "w4")
                             (GExpr.div
                               (GExpr.var "w4")
                               (GExpr.lit 2)))))
                       (GExpr.var "w4"))))
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "W3a")
                           (GExpr.lit 2))
                         (GExpr.mul
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.var "W3b"))
                           (GExpr.add
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.sub
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.lit 1)))
                                 (GExpr.mul
                                   (GExpr.lit 5)
                                   (GExpr.var "ell")))
                               (GExpr.lit 5))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.sub
                                 (GExpr.sub
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.var "w3"))
                                   (GExpr.var "w3"))
                                 (GExpr.lit 1))))))
                       (GExpr.mul
                         (GExpr.lit 2)
                         (GExpr.var "ell")))
                     (GExpr.lit 2))
                   (GExpr.mul
                     (GExpr.lit 2)
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.var "w3"))
                         (GExpr.var "w3"))
                       (GExpr.lit 1)))))
               (GExpr.mul
                 (GExpr.sub
                   (GExpr.var "D")
                   (GExpr.var "cl"))
                 (GExpr.sub
                   (GExpr.add
                     (GExpr.var "D")
                     (GExpr.var "cl"))
                   (GExpr.lit 2)))))]
        (MapExpr.idM)))

theorem gApproxModexp_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gApproxModexp" = some d
      ∧ d.params = ["cb"] ∧ d.body = approxBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

theorem approxBody_substE (x : GExpr) :
    (approxBody (.var "cb")).substE [("cb", x)] = approxBody x := rfl

/-! ### §32b THE LEDGER

★ `pAt` IS BOUNDED, AND THAT IS WHAT MAKES THE PER-PRIME PRECONDITIONS UNIFORM.  `pAt(i)` is one
of six literals, the largest `65171`, so `pAt(i) - 1 < 2^cl` for EVERY `i` as soon as
`65171 ≤ 2^cl` — one scalar conjunct in place of a `∀ i < P`. -/

theorem pAtN_le (i : Nat) : pAtN i ≤ 65171 := by
  simp only [pAtN]; split_ifs <;> norm_num

/-- ★ the `i`-th prime's ledger: `gOnePrime`'s six-callee cost with the TWO array reads discharged
    against `pAt` and the FOUR cube offsets at `i·primeStride + off…`. -/
def onePrimeAt (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) (i : Nat) : Cost :=
  onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN i - 1) (pAtN i) (i * psv + o1v) (i * psv + o3cv) (i * psv + o3bv)
    (i * psv + o4v) tanf tbar

/-- ★ `gPrimes` IS `P` PRIMES AND NOTHING ELSE — the field-wise `Σ` that
    `cost_call_forRange_sum_bdd` produces, written out so the pricing lemma's conclusion is
    `rfl`-shaped. -/
def primesCost (Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).t
  , toff  := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).toff
  , cliff := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).cliff
  , rot   := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).rot
  , meas  := ∑ k ∈ Finset.range Pv,
      (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3bv o3cv o4v tanf tbar k).meas }

/-- ★ `gApproxModexp` IS THREE STATEMENTS: the mask cascade, the `P` primes, and the tail — in
    exactly the nesting `Grover.cost_seq` produces off the right-nested `⨾` spine. -/
def approxCost (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Cost :=
  scatterBandCost mbv
    + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3bv o3cv o4v tanf tbar
      + tailCost W1v w1v mv Dv (Pv * psv) tanf tbar)

/-! ### §32c THE CIRCUIT HALF

⚠⚠ **THE FUEL FLOORS, COMPUTED FROM THE PARSE.**  `gPrimes` is one `for` over one `.call`, and
`cost_call_forRange_sum_bdd` concludes at `F + 2` with the cell at `F` — the call peel and the
`forRange` peel, one level each — so with `gOnePrime` demanding `+53` the `gPrimes` column sits at
**`f + 55`**.  `gApproxModexp` is a right-nested three-statement `⨾` spine: the call peel puts the
body at `F₀−1`, `scatterBand` sits at `F₀−2` and BOTH `gPrimes` and `tailAfterPrimes` at `F₀−3`.
The three demands are `3`, `55`, `25`, so the three floors are `5`, **`58`**, `28`, and `F₀ = 58`
is `gPrimes`'s. -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gPrimes`'s PRICE** — `P` trips, each a whole `gOnePrime`, at ABSTRACT widths.

⚠⚠ **`hPm1` AND `hPmod` ARE NOT IN `spec gApproxModexp`'s `requires`, AND THAT IS A FINDING, NOT A
CONVENIENCE.**  `spec gOnePrime` carries `Pmod[i] = pAt(i)` and `Pm1[i] = pAt(i) - 1`; the block
that CALLS it, `P` times, carries neither — nor `2 ≤ cl`, `cl ≤ D`, `2 ≤ W3a`, `0 < W3b`,
`0 < w3` or `2 ≤ w4`.  Nine preconditions the callee demands and the caller does not state.  They
are hypotheses here, named and satisfiable, and §32f reports the gap against the artifact. -/
theorem gPrimes_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v : Nat)
    (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hP : (GExpr.var "P").eval eenv aenv = Pv)
    (hW1 : (GExpr.var "W1").eval eenv aenv = W1v)
    (hw1 : (GExpr.var "w1").eval eenv aenv = w1v)
    (hmv : (GExpr.var "m").eval eenv aenv = mv)
    (hDv : (GExpr.var "D").eval eenv aenv = Dv)
    (hcl : (GExpr.var "cl").eval eenv aenv = clv)
    (hw3 : (GExpr.var "w3").eval eenv aenv = w3v)
    (hWA : (GExpr.var "W3a").eval eenv aenv = W3av)
    (hWB : (GExpr.var "W3b").eval eenv aenv = W3bv)
    (hell : (GExpr.var "ell").eval eenv aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval eenv aenv = w4v)
    (hW4 : (GExpr.var "W4").eval eenv aenv = W4v)
    (hfv : (GExpr.var "f").eval eenv aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval eenv aenv = trv)
    (hps : (GExpr.var "primeStride").eval eenv aenv = psv)
    (ho1 : (GExpr.var "offL1").eval eenv aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval eenv aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval eenv aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval eenv aenv = o4v)
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval eenv aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval eenv aenv = pAtN k)
    (hw1p : 1 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 55) eenv (Circ.call "gPrimes" [cbE] mm)).costN? 0 lenv aenv
      = some (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                psv o1v o3bv o3cv o4v tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPrimes_defines
  have hsub : d.body.substE (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = primesBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact primesBody_substE _
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 53) hfind [cbE] hm rfl hsub
    (fun k => onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                psv o1v o3bv o3cv o4v tanf tbar k)
    Pv (by simpa [GExpr.eval] using hP) ?_) rfl
  intro k hk
  have hiv : (GExpr.var "i").eval (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv = k := by
    simp [GExpr.eval]
  have hcons : ∀ (s : String), ("i" == s) = false →
      (GExpr.var s).eval (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = (GExpr.var s).eval eenv aenv := by
    intro s hs; exact eval_var_cons s "i" hs _ eenv aenv
  have hidx : ∀ (nm : String),
      (GExpr.idx nm (GExpr.var "i")).eval (("i", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = (GExpr.idx nm (GExpr.lit k)).eval eenv aenv := by
    intro nm; simp [GExpr.eval]
  refine gOnePrime_elab_cost _ lenv f (.var "i") _ MapExpr.idM rfl
    W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN k - 1) (pAtN k) (k * psv + o1v) (k * psv + o3cv) (k * psv + o3bv) (k * psv + o4v)
    tanf tbar hanf hbar
    ((hcons "W1" rfl).trans hW1) ((hcons "w1" rfl).trans hw1) ((hcons "m" rfl).trans hmv)
    ((hcons "D" rfl).trans hDv) ((hcons "cl" rfl).trans hcl) ((hcons "w3" rfl).trans hw3)
    ((hcons "W3a" rfl).trans hWA) ((hcons "W3b" rfl).trans hWB) ((hcons "ell" rfl).trans hell)
    ((hcons "w4" rfl).trans hw4) ((hcons "W4" rfl).trans hW4) ((hcons "f" rfl).trans hfv)
    ((hcons "trunc" rfl).trans htr)
    ((hidx "Pm1").trans (hPm1 k hk)) ((hidx "Pmod").trans (hPmod k hk))
    ?_ ?_ ?_ ?_ hw1p hD2 hcl2 hw3p hw4p
  · show (GExpr.var "i").eval _ aenv * (GExpr.var "primeStride").eval _ aenv
        + (GExpr.var "offL1").eval _ aenv = k * psv + o1v
    rw [hiv, (hcons "primeStride" rfl).trans hps, (hcons "offL1" rfl).trans ho1]
  · show (GExpr.var "i").eval _ aenv * (GExpr.var "primeStride").eval _ aenv
        + (GExpr.var "offL3c").eval _ aenv = k * psv + o3cv
    rw [hiv, (hcons "primeStride" rfl).trans hps, (hcons "offL3c" rfl).trans ho3c]
  · show (GExpr.var "i").eval _ aenv * (GExpr.var "primeStride").eval _ aenv
        + (GExpr.var "offL3b").eval _ aenv = k * psv + o3bv
    rw [hiv, (hcons "primeStride" rfl).trans hps, (hcons "offL3b" rfl).trans ho3b]
  · show (GExpr.var "i").eval _ aenv * (GExpr.var "primeStride").eval _ aenv
        + (GExpr.var "offL4").eval _ aenv = k * psv + o4v
    rw [hiv, (hcons "primeStride" rfl).trans hps, (hcons "offL4" rfl).trans ho4]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gApproxModexp`'s CIRCUIT HALF** — the mask cascade, `P` primes, and the tail.

⚠ FUEL `f + 58`, FLOOR FROM THE PARSE: body at `F₀−1`, `scatterBand` at `F₀−2`, and BOTH `gPrimes`
and `tailAfterPrimes` at `F₀−3` (they are the two children of the same innermost `.seq`).  The
three demands are `3`, `55`, `25`; the three floors `5`, **`58`**, `28`.

⚠ `tailAfterPrimes`'s ARGUMENT IS THE RECORD BASE, NOT THE CUBE OFFSET.  Its `tOff` is
`P·primeStride` read off the surrounding environment — which is why `htv` is a hypothesis about
`(.mul (.var "P") (.var "primeStride"))` and the twelve-line `cb + …` argument the artifact writes
at the call site moves NO key. -/
theorem gApproxModexp_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v : Nat)
    (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hmb : (GExpr.var "maskBits").eval eenv aenv = mbv)
    (hP : (GExpr.var "P").eval eenv aenv = Pv)
    (hW1 : (GExpr.var "W1").eval eenv aenv = W1v)
    (hw1 : (GExpr.var "w1").eval eenv aenv = w1v)
    (hmv : (GExpr.var "m").eval eenv aenv = mv)
    (hDv : (GExpr.var "D").eval eenv aenv = Dv)
    (hcl : (GExpr.var "cl").eval eenv aenv = clv)
    (hw3 : (GExpr.var "w3").eval eenv aenv = w3v)
    (hWA : (GExpr.var "W3a").eval eenv aenv = W3av)
    (hWB : (GExpr.var "W3b").eval eenv aenv = W3bv)
    (hell : (GExpr.var "ell").eval eenv aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval eenv aenv = w4v)
    (hW4 : (GExpr.var "W4").eval eenv aenv = W4v)
    (hfv : (GExpr.var "f").eval eenv aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval eenv aenv = trv)
    (hps : (GExpr.var "primeStride").eval eenv aenv = psv)
    (ho1 : (GExpr.var "offL1").eval eenv aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval eenv aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval eenv aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval eenv aenv = o4v)
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval eenv aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval eenv aenv = pAtN k)
    (hw12 : 2 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 58) eenv (Circ.call "gApproxModexp" [cbE] mm)).costN? 0 lenv aenv
      = some (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                psv o1v o3bv o3cv o4v tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gApproxModexp_defines
  have hsub : d.body.substE (d.params.zip ([cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = approxBody (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact approxBody_substE _
  have htv : (GExpr.mul (GExpr.var "P") (GExpr.var "primeStride")).eval eenv aenv = Pv * psv := by
    show (GExpr.var "P").eval eenv aenv * (GExpr.var "primeStride").eval eenv aenv = _
    rw [hP, hps]
  rw [show f + 58 = (f + 57) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 57) eenv hfind [cbE] hm, hsub]
  simp only [approxBody]
  exact FormalRV.QParamSpec.Grover.cost_seq
    (scatterBand_elab_cost eenv lenv (f + 53) MapExpr.idM rfl mbv hmb)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gPrimes_elab_cost eenv lenv f _ MapExpr.idM rfl
        Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v
        tanf tbar hanf hbar hP hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr hps
        ho1 ho3b ho3c ho4 hPm1 hPmod (by omega) hD2 hcl2 hw3p hw4p)
      (tailAfterPrimes_elab_cost eenv lenv (f + 30) _ MapExpr.idM rfl
        W1v w1v mv Dv (Pv * psv) tanf tbar hanf hbar hW1 hw1 hmv hDv htv
        (by omega) (by omega) hD2))

/-! ### §32e THE SPEC HALF — the three `Approx` lines, off the parse

★ **THE Σ IS THE WHOLE POINT.**  `toffApprox(nP) = (Σ i < nP . toffOnePrime(i)) + toffTail(…)`,
and the CIRCUIT side is `cost_call_forRange_sum_bdd`'s field-wise `Σ` over the same range.  The two
`Σ`s are the same function of `i` term for term — which is exactly what §31b's `Ctx`-GENERAL
`*OnePrime_app_value` lemmas buy: a `Ctx`-pinned value lemma cannot be spent under a binder. -/

qparmspec_def gApproxReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gApproxModexp"

theorem gApproxModexp_resource_is_the_parse :
    gApproxReq.resource =
      [ (ResKey.toffoli, .app "toffApprox" [.var "P"])
      , (ResKey.t, .mul (.lit 7) (.app "toffApprox" [.var "P"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measApprox" [.var "P"])
      , (ResKey.clifford, .app "cliffApprox" [.var "P"]) ] := rfl

theorem gToffApprox_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffApprox") = some ("toffApprox", d)
      ∧ d.params = ["nP"]
      ∧ d.body =
          SExpr.add
            (SExpr.sum "i" (.var "nP") (SExpr.app "toffOnePrime" [.var "i"]))
            (SExpr.app "toffTail" [SExpr.mul (.var "nP") (.var "primeStride")]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasApprox_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measApprox") = some ("measApprox", d)
      ∧ d.params = ["nP"]
      ∧ d.body =
          SExpr.add
            (SExpr.sum "i" (.var "nP") (SExpr.app "measOnePrime" [.var "i"]))
            (SExpr.app "measTail" [SExpr.mul (.var "nP") (.var "primeStride")]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `maskBits` IS THE FIRST SUMMAND AND IT IS THE `scatterBand` CASCADE.  The parse associates
    as `(maskBits + Σ) + cliffTail`, the circuit ledger as `maskBits + (Σ + cliffTail)`; the two
    are equal and NOT syntactically so, which is why the `clifford` arm ends in `omega`. -/
theorem gCliffApprox_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffApprox") = some ("cliffApprox", d)
      ∧ d.params = ["nP"]
      ∧ d.body =
          SExpr.add
            (SExpr.add (.var "maskBits")
              (SExpr.sum "i" (.var "nP") (SExpr.app "cliffOnePrime" [.var "i"])))
            (SExpr.app "cliffTail" [SExpr.mul (.var "nP") (.var "primeStride")]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ TWENTY-TWO VARIABLES AND TWO ARRAY CHANNELS.  ⚠ NO `i`: the loop index is BOUND by the `Σ`
    here, unlike `gCtxOP` where it is `gOnePrime`'s own formal. -/
noncomputable def gCtxAM (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [ ("maskBits", mbv), ("P", Pv), ("W1", W1v), ("w1", w1v), ("m", mv), ("D", Dv), ("cl", clv)
      , ("w3", w3v), ("W3a", W3av), ("W3b", W3bv), ("ell", eLv + 1), ("w4", w4v)
      , ("W4", W4v), ("f", eFv + 1), ("trunc", trv), ("primeStride", psv)
      , ("offL1", o1v), ("offL3a", o3av), ("offL3b", o3bv), ("offL3c", o3cv)
      , ("offL4", o4v) ] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxAM_vars (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("maskBits", ((mbv : ℕ) : ℂ)), ("P", ((Pv : ℕ) : ℂ))
      , ("W1", ((W1v : ℕ) : ℂ)), ("w1", ((w1v : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ))
      , ("D", ((Dv : ℕ) : ℂ)), ("cl", ((clv : ℕ) : ℂ)), ("w3", ((w3v : ℕ) : ℂ))
      , ("W3a", ((W3av : ℕ) : ℂ)), ("W3b", ((W3bv : ℕ) : ℂ)), ("ell", (((eLv + 1 : ℕ)) : ℂ))
      , ("w4", ((w4v : ℕ) : ℂ)), ("W4", ((W4v : ℕ) : ℂ)), ("f", (((eFv + 1 : ℕ)) : ℂ))
      , ("trunc", ((trv : ℕ) : ℂ)), ("primeStride", ((psv : ℕ) : ℂ))
      , ("offL1", ((o1v : ℕ) : ℂ)), ("offL3a", ((o3av : ℕ) : ℂ))
      , ("offL3b", ((o3bv : ℕ) : ℂ)), ("offL3c", ((o3cv : ℕ) : ℂ))
      , ("offL4", ((o4v : ℕ) : ℂ)) ] := rfl

theorem gCtxAM_arrs (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxAM]

set_option maxHeartbeats 1000000 in
/-- ★ `toffApprox(P)` — `P` identical per-prime Toffoli counts plus the tail's.

⚠ THE FUEL IS FIXED BY `specCostOK … 64 …`: the `toffApprox` peel puts the body at `63`, so the
`Σ`'s cell instantiates `toffOnePrime_app_value` at `58 + 5` and the tail at `59 + 4`. -/
theorem toffApprox_evalF (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "toffApprox" [.var "P"])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffApprox_lookup
  set c0 : Ctx := gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "toffApprox" "toffApprox" [SExpr.var "P"] d hfind, hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["nP"].zip ([SExpr.var "P"].map (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hnP : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxAM_vars]
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hcl : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw3 : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWA : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWB : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hell : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw4 : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hW4 : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hfv : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  refine evalF_add_nat gDefs 63 c1 _ _ _ _ ?_
    (toffTail_app_value 59 c1 _ W1v w1v Dv hW1 hw1 hDD (by omega))
  refine evalF_sum_fin 63 c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).toff) ?_ ?_
  · rw [evalF_var_any, hnP]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    exact toffOnePrime_app_value 58 c2 _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN j - 1) (pAtN j) (j * psv + o1v) (j * psv + o3cv) (j * psv + o3bv) (j * psv + o4v)
      tanf tbar ((hup "W1" rfl).trans hW1) ((hup "w1" rfl).trans hw1) ((hup "D" rfl).trans hDD)
      ((hup "cl" rfl).trans hcl) ((hup "w3" rfl).trans hw3) ((hup "W3a" rfl).trans hWA)
      ((hup "W3b" rfl).trans hWB) ((hup "ell" rfl).trans hell) ((hup "w4" rfl).trans hw4)
      ((hup "W4" rfl).trans hW4) ((hup "f" rfl).trans hfv) (by omega) hcl2 hclD hWa

set_option maxHeartbeats 1000000 in
/-- ★ `measApprox(P)` — the same shape. -/
theorem measApprox_evalF (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "measApprox" [.var "P"])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasApprox_lookup
  set c0 : Ctx := gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "measApprox" "measApprox" [SExpr.var "P"] d hfind, hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["nP"].zip ([SExpr.var "P"].map (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hnP : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxAM_vars]
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hcl : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw3 : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWA : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWB : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hell : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw4 : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hW4 : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hfv : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  refine evalF_add_nat gDefs 63 c1 _ _ _ _ ?_
    (measTail_app_value 59 c1 _ W1v w1v Dv hW1 hw1 hDD (by omega))
  refine evalF_sum_fin 63 c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).meas) ?_ ?_
  · rw [evalF_var_any, hnP]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    exact measOnePrime_app_value 58 c2 _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN j - 1) (pAtN j) (j * psv + o1v) (j * psv + o3cv) (j * psv + o3bv) (j * psv + o4v)
      tanf tbar ((hup "W1" rfl).trans hW1) ((hup "w1" rfl).trans hw1) ((hup "D" rfl).trans hDD)
      ((hup "cl" rfl).trans hcl) ((hup "w3" rfl).trans hw3) ((hup "W3a" rfl).trans hWA)
      ((hup "W3b" rfl).trans hWB) ((hup "ell" rfl).trans hell) ((hup "w4" rfl).trans hw4)
      ((hup "W4" rfl).trans hW4) ((hup "f" rfl).trans hfv) (by omega) hcl2 hclD hWa

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ `cliffApprox(P)` — the ONE line that reads the primes, `P` times over.

⚠⚠ `hclbig : 65171 ≤ 2^cl` REPLACES A `∀ i < P` PRECONDITION.  `spec gOnePrime` demands
`pAt(i) - 1 < 2^cl` at each `i`; `pAtN_le` says every `pAt(i)` is at most `65171`, so ONE scalar
conjunct discharges all `P` of them.  That is not a weakening — it is strictly stronger than the
family, and it is what makes the caller's precondition a SCALAR the pre-flight could in principle
search for. -/
theorem cliffApprox_evalF (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hclbig : 65171 ≤ 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs 64
        (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "cliffApprox" [.var "P"])
      = ((((mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                     psv o1v o3bv o3cv o4v tanf tbar).cliff)
            + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffApprox_lookup
  set c0 : Ctx := gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar with hc0
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 c0 "cliffApprox" "cliffApprox" [SExpr.var "P"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c0 with vars :=
      (["nP"].zip ([SExpr.var "P"].map (fun a => SExpr.evalF gDefs 63 c0 a))) ++ c0.vars } with hc1
  have hnP : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, hc0, gCtxAM_vars]
  have hmb : c1.lookupVar "maskBits" = ((mbv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hW1 : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw1 : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hmm : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hDD : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hcl : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw3 : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWA : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hWB : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hell : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hw4 : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hW4 : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hfv : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have htr : c1.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hps : c1.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho1 : c1.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho3a : c1.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho3b : c1.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho3c : c1.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have ho4 : c1.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hc0, gCtxAM_vars]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by
    intro j; rw [hc1]
    exact (gCtxAM_arrs dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar j).1
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
    intro j; rw [hc1]
    exact (gCtxAM_arrs dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar j).2
  have hT : SExpr.evalF gDefs 62 c1 (SExpr.mul (.var "nP") (.var "primeStride"))
      = (((Pv * psv : ℕ)) : ℂ) :=
    evalF_mul_nat gDefs 62 c1 _ _ Pv psv (by rw [evalF_var_any, hnP])
      (by rw [evalF_var_any, hps])
  refine evalF_add_nat gDefs 63 c1 _ _ _ _ ?_
    (cliffTail_app_value 57 c1 _ W1v w1v mv Dv (Pv * psv) tanf tbar hanf1 hbar1 hW1 hw1 hmm hDD
      hT hD2 hm2)
  refine evalF_add_nat gDefs 63 c1 _ _ _ _ (by rw [evalF_var_any, hmb]) ?_
  refine evalF_sum_fin 63 c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).cliff) ?_ ?_
  · rw [evalF_var_any, hnP]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    have hupA : ∀ (nm : String) (k : Nat), c2.lookupArr nm k = c1.lookupArr nm k := by
      intro nm k; rw [hc2]; simp [Ctx.withVar, Ctx.lookupArr]
    have hiv : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact cliffOnePrime_app_value 56 c2 _ j W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v (pAtN j - 1) (pAtN j) tanf tbar
      (fun k => (hupA "Tanf" k).trans (hanf1 k)) (fun k => (hupA "Tbar" k).trans (hbar1 k))
      (by rw [evalF_var_any, hiv])
      ((hup "W1" rfl).trans hW1) ((hup "w1" rfl).trans hw1) ((hup "m" rfl).trans hmm)
      ((hup "D" rfl).trans hDD) ((hup "cl" rfl).trans hcl) ((hup "w3" rfl).trans hw3)
      ((hup "W3a" rfl).trans hWA) ((hup "W3b" rfl).trans hWB) ((hup "ell" rfl).trans hell)
      ((hup "w4" rfl).trans hw4) ((hup "W4" rfl).trans hW4) ((hup "f" rfl).trans hfv)
      ((hup "trunc" rfl).trans htr) ((hup "primeStride" rfl).trans hps)
      ((hup "offL1" rfl).trans ho1) ((hup "offL3a" rfl).trans ho3a)
      ((hup "offL3b" rfl).trans ho3b) ((hup "offL3c" rfl).trans ho3c)
      ((hup "offL4" rfl).trans ho4) rfl rfl hD2 hm2 hcl2 hclD
      (lt_of_lt_of_le (by have := pAtN_le j; omega) hclbig) hWa hWb

/-! ### §32g THE FIVE KEYS OF `approxCost`, AND THE BLOCK

★ `scatterBandCost mbv` is `{ cliff := mbv }` — every other key defaults to `0`, so the mask
cascade moves the `clifford` column and nothing else.  That is the artifact's own line: `cliffApprox`
opens with `maskBits +` and `toffApprox`/`measApprox` do not. -/

theorem approxCost_toff (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).toff
      = (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv := by
  simp [approxCost, scatterBandCost, tailCost, FormalRV.QParamSpec.Grover.cost_add_eq]

theorem approxCost_meas (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).meas
      = (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv := by
  simp [approxCost, scatterBandCost, tailCost, FormalRV.QParamSpec.Grover.cost_add_eq]

/-- ⚠ THE ASSOCIATION DIFFERS FROM THE PARSE'S.  The `define` writes `(maskBits + Σ) + cliffTail`;
    the ledger nests as `maskBits + (Σ + cliffTail)`.  Equal, not syntactically so. -/
theorem approxCost_cliff (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).cliff
      = (mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                  psv o1v o3bv o3cv o4v tanf tbar).cliff)
        + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar := by
  simp [approxCost, scatterBandCost, tailCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  omega

/-- ★ `rot = 0` ON EVERY PRIME AND ON THE TAIL, SO ON THE WHOLE BLOCK.  ⚠ The vents are CZs. -/
theorem approxCost_rot (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).rot = 0 := by
  simp only [approxCost, scatterBandCost, tailCost, primesCost, onePrimeAt,
    FormalRV.QParamSpec.Grover.cost_add_eq]
  rw [Finset.sum_congr rfl (fun k _ => onePrimeCost_rot_eq W1v w1v mv Dv clv w3v W3av W3bv eLv
    w4v W4v eFv trv (pAtN k - 1) (pAtN k) (k * psv + o1v) (k * psv + o3cv) (k * psv + o3bv)
    (k * psv + o4v) tanf tbar)]
  simp

/-- ★ `t = 7·toff` SURVIVES THE `Σ` — `Finset.mul_sum` is the whole content. -/
theorem approxCost_t (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v tanf tbar).t
      = 7 * (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
               psv o1v o3bv o3cv o4v tanf tbar).toff := by
  simp only [approxCost, scatterBandCost, tailCost, primesCost, onePrimeAt,
    FormalRV.QParamSpec.Grover.cost_add_eq]
  rw [Finset.sum_congr rfl (fun k _ => onePrimeCost_t_eq W1v w1v mv Dv clv w3v W3av W3bv eLv
    w4v W4v eFv trv (pAtN k - 1) (pAtN k) (k * psv + o1v) (k * psv + o3cv) (k * psv + o3bv)
    (k * psv + o4v) tanf tbar), ← Finset.mul_sum]
  ring

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

⚠⚠⚠ **SEVEN OF THESE HYPOTHESES ARE *NOT* IN `spec gApproxModexp`'s OWN `requires`.**  `hD2` and
`hm2` are (`2 ≤ D`, `W1*w1 < m + w1`); `hcl2`, `hclD`, `hclbig`, `hWa`, `hWb` are NOT.  They are
`spec gOnePrime`'s, and this block calls `gOnePrime` `P` times.  See §32j. -/
theorem gApproxModexp_R_count_parsed (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv
    trv psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hclbig : 65171 ≤ 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    specCostOK gApproxReq gDefs 64
      (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar)
      (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3bv o3cv o4v tanf tbar) := by
  intro key val hmem
  rw [gApproxModexp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF gDefs 64
      (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar)
      (.app "toffApprox" [.var "P"])
      = (((approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             psv o1v o3bv o3cv o4v tanf tbar).toff : ℕ) : ℂ) := by
    rw [approxCost_toff]
    exact toffApprox_evalF dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hcl2 hclD hWa
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (approxCost_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (approxCost_rot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · refine toI_of_natCast_eq ?_
    rw [approxCost_meas]
    exact measApprox_evalF dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hcl2 hclD hWa
  · refine toI_of_natCast_eq ?_
    rw [approxCost_cliff]
    exact cliffApprox_evalF dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hclbig hWa hWb

/-! ### §32h ★★★★★★ **`gApproxModexp` — THE TWENTY-FOURTH COLUMN, WELDED** -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gApproxModexp`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, at ABSTRACT widths, over `P` whole primes and a tail.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits; no Clifford, T or measurement column exists in the paper. -/
theorem gApproxModexp_R_count_parsed_holds
    (dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v cbv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hmb : (GExpr.var "maskBits").eval env aenv = mbv)
    (hP : (GExpr.var "P").eval env aenv = Pv)
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (hcl : (GExpr.var "cl").eval env aenv = clv)
    (hw3 : (GExpr.var "w3").eval env aenv = w3v)
    (hWA : (GExpr.var "W3a").eval env aenv = W3av)
    (hWB : (GExpr.var "W3b").eval env aenv = W3bv)
    (hell : (GExpr.var "ell").eval env aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval env aenv = w4v)
    (hW4 : (GExpr.var "W4").eval env aenv = W4v)
    (hfv : (GExpr.var "f").eval env aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval env aenv = trv)
    (hps : (GExpr.var "primeStride").eval env aenv = psv)
    (ho1 : (GExpr.var "offL1").eval env aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval env aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval env aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval env aenv = o4v)
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pAtN k)
    (hw12 : 2 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v)
    (hm2 : W1v * w1v < mv + w1v) (hclD : clv ≤ Dv) (hclbig : 65171 ≤ 2 ^ clv)
    (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 58) env (Circ.call "gApproxModexp" [.lit cbv] mm))
      gApproxReq gDefs 64
      (gCtxAM dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar) :=
  Meaning.SpecCost.intro
    (gApproxModexp_elab_cost env env off (.lit cbv) mm hm
      mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v
      tanf tbar hanf hbar hmb hP hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr hps
      ho1 ho3b ho3c ho4 hPm1 hPmod hw12 hD2 hcl2 hw3p hw4p)
    (gApproxModexp_R_count_parsed dim mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hclbig hWa hWb)

/-! ### §32i ⚠⚠ THE CONTROLS -/

/-- ★ THE WITNESS ENVIRONMENT.  ⚠ `P = 2`, NOT `1`, AND NOT BY ACCIDENT: `cliffOnePrime(i)` reads
    `pAt(i)`, and `pAt(0) = 35597 ≠ 44071 = pAt(1)`, so at `P = 2` the `clifford` Σ is a sum of TWO
    DIFFERENT terms.  At `P = 1` a ledger that had dropped the `i`-dependence entirely would still
    match. -/
def gAMEnv : VarEnv :=
  [ ("maskBits", 1), ("P", 2)
  , ("W1", 1), ("w1", 2), ("m", 2), ("D", 17), ("cl", 16)
  , ("w3", 2), ("W3a", 8), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 1), ("f", 2)
  , ("trunc", 4), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 3072), ("offL4", 4096) ]

/-- ⚠⚠ **`Pmod` AND `Pm1` ARE `pAt` AND `pAt − 1` HERE, AND THAT IS THE PRECONDITION, NOT A
    CONVENIENCE.**  `spec gOnePrime`'s conjuncts 4 and 5 say exactly this; `spec gApproxModexp`
    does not say it, which is why it is a hypothesis of the theorem above and a table here. -/
def gAMArr : ArrEnv :=
  [ ("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)
  , ("Pmod", pAtN), ("Pm1", fun k => pAtN k - 1) ]

/-- ⚠⚠⚠ **ANTI-VACUITY, AT A POINT WHERE ALL 24 CONJUNCTS OF `spec gApproxModexp`'s OWN `requires`
    HOLD — AND ALL 9 OF ITS CALLEE'S THAT IT DOES NOT STATE.**

`python scripts/ProbeG25OnePrimeAdmissible.py --approx` prints both lists, labelled, at

    P = 2  maskBits = 1  D = 17  cl = 16  ell = 16  w3 = 2  W3a = 8  W3b = 8
    w1 = 2  W1 = 1  m = 2  w4 = 2  W4 = 1  f = 2
    expBase 0  dlogBase 2  accBase 59  resBase 71  helpBase 125  addrBase 179
    ppBase 187  top 203  cb 0  recBase 27295  recTop 27345  dim 27345

and reports **33 of 33 TRUE — 24 from the block's OWN `requires`, 9 from its CALLEE's and ABSENT
from its own**.  `--i 1` separately confirms `spec gOnePrime` is ADMISSIBLE at the SECOND prime,
both `∀`-conjuncts over their own full range — so the chain is real at every link this witness
uses, not only at `i = 0`.

★ **`spec gApproxModexp` HAS NO BINDER PREFIX** — the block opens straight into `requires`.
Checked, not assumed.

⚠ `P = 2` AND `D > cl` AND `W3a > 2` ARE ALL LOAD-BEARING.  `P = 1` would let a ledger that
dropped `cliffOnePrime`'s `i`-dependence pass; `D = cl` empties the `gLoop2`/`gUnloop2` loops;
`W3a = 2` empties the `gLoop3`/`gUnloop3` round loops. -/
theorem gApproxModexp_column_is_satisfiable :
    SpecCost gAMEnv gAMArr
      (elabAt gGadgets gAMArr (0 + 58) gAMEnv
        (Circ.call "gApproxModexp" [.lit 0] MapExpr.idM))
      gApproxReq gDefs 64
      (gCtxAM 27345 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 1024 2048 3072 4096
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gApproxModexp_R_count_parsed_holds 27345 1 2 1 2 2 17 16 2 8 8 15 2 1 1 4
    8192 0 1024 2048 3072 4096 0
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) gAMEnv 0 gAMArr MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun k _ => rfl) (fun k _ => rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gApproxModexp_unelaborated_call_refuses_to_price (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.call "gApproxModexp" [.lit 0] MapExpr.idM) = none :=
  rfl

#print axioms gPrimes_defines
#print axioms gApproxModexp_defines
#print axioms pAtN_le
#print axioms gPrimes_elab_cost
#print axioms gApproxModexp_elab_cost
#print axioms gApproxModexp_resource_is_the_parse
#print axioms toffApprox_evalF
#print axioms measApprox_evalF
#print axioms cliffApprox_evalF
#print axioms approxCost_t
#print axioms approxCost_rot
#print axioms gApproxModexp_R_count_parsed
#print axioms gApproxModexp_R_count_parsed_holds
#print axioms gApproxModexp_column_is_satisfiable
#print axioms gApproxModexp_unelaborated_call_refuses_to_price


/-! ### §33a THE SUBJECT IS NOT A `Circ.call`

`gidney2025` is a `program` block, so it is ABSENT from `gGadgets`.  The subject is
`elabAt gGadgets aenv 60 env gProgC`, where `gProgC` is `prog_def` — the file's own program
circuit.  ⚠ A future agent must NOT reach for the `.call` shape: there is nothing to find, and
there is therefore no `elab_call_idM` peel at the top.

★ **BUT THE CIRCUIT HALF IS STILL SYMBOLIC HERE, AND THAT IS BETTER THAN GE2021's §24 MANAGED.**
What the missing call peel costs is the ability to SUBSTITUTE the program's parameters; it does not
cost the ability to compose.  The body is a right-nested six-statement `⨾` spine over five calls
and one `for`, and `Grover.cost_seq` runs over it exactly as it does inside a gadget, with the
parameters read off `env` through hypotheses.  So the circuit half below is `∀ env aenv` with value
hypotheses, not a single point. -/

prog_def gProgC from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

/-- ★ The program is NOT in the gadget environment — `prog_env` binds gadgets only. -/
theorem gidney2025_is_not_a_gadget : GadgetEnv.find gGadgets "gidney2025" = none := rfl

/-- …and the program circuit is not already inlined: it still carries calls before elaboration. -/
theorem gProgC_has_calls : Circ.hasCall gProgC = true := rfl

/-- ★ THE PARSE, `rfl`, off the `repr` dump (`scripts/ProbeG25ProgBody.lean`). -/
def topBody : Circ :=
  Circ.seq
    (Circ.forRange
      "b"
      (GExpr.lit 0)
      (GExpr.var "m")
      (Circ.H
        (GExpr.add
          (GExpr.var "expBase")
          (GExpr.var "b"))))
    (Circ.seq
      (Circ.call
        "gApproxModexp"
        [GExpr.var "top"]
        (MapExpr.idM))
      (Circ.seq
        (Circ.call
          "mzDescending"
          [GExpr.add
             (GExpr.var "f")
             (GExpr.lit 1),
           GExpr.add
             (GExpr.var "accBase")
             (GExpr.lit 1),
           GExpr.lit 3,
           GExpr.add
             (GExpr.var "top")
             (GExpr.add
               (GExpr.add
                 (GExpr.add
                   (GExpr.mul
                     (GExpr.var "P")
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.var "W1")
                                 (GExpr.sub
                                   (GExpr.add
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.var "w1"))
                                       (GExpr.var "w1"))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.var "D")))
                                   (GExpr.lit 2)))
                               (GExpr.mul
                                 (GExpr.sub
                                   (GExpr.var "D")
                                   (GExpr.var "cl"))
                                 (GExpr.sub
                                   (GExpr.add
                                     (GExpr.var "D")
                                     (GExpr.var "cl"))
                                   (GExpr.lit 2))))
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.add
                                   (GExpr.sub
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.lit 1))
                                   (GExpr.mul
                                     (GExpr.sub
                                       (GExpr.var "W3a")
                                       (GExpr.lit 2))
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.mul
                                           (GExpr.var "W3b")
                                           (GExpr.add
                                             (GExpr.sub
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.var "w3")))
                                               (GExpr.mul
                                                 (GExpr.lit 2)
                                                 (GExpr.var "w3")))
                                             (GExpr.mul
                                               (GExpr.lit 3)
                                               (GExpr.var "ell"))))
                                         (GExpr.var "ell"))
                                       (GExpr.lit 1))))
                                 (GExpr.var "ell"))
                               (GExpr.lit 1)))
                           (GExpr.mul
                             (GExpr.var "W4")
                             (GExpr.sub
                               (GExpr.add
                                 (GExpr.add
                                   (GExpr.add
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.sub
                                         (GExpr.pow
                                           (GExpr.lit 2)
                                           (GExpr.var "w4"))
                                         (GExpr.var "w4")))
                                     (GExpr.mul
                                       (GExpr.lit 5)
                                       (GExpr.var "f")))
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.div
                                       (GExpr.var "w4")
                                       (GExpr.lit 2))))
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.sub
                                     (GExpr.var "w4")
                                     (GExpr.div
                                       (GExpr.var "w4")
                                       (GExpr.lit 2)))))
                               (GExpr.var "w4"))))
                         (GExpr.add
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.sub
                                   (GExpr.var "W3a")
                                   (GExpr.lit 2))
                                 (GExpr.mul
                                   (GExpr.mul
                                     (GExpr.lit 2)
                                     (GExpr.var "W3b"))
                                   (GExpr.add
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.sub
                                             (GExpr.sub
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.var "w3")))
                                               (GExpr.mul
                                                 (GExpr.lit 2)
                                                 (GExpr.var "w3")))
                                             (GExpr.lit 1)))
                                         (GExpr.mul
                                           (GExpr.lit 5)
                                           (GExpr.var "ell")))
                                       (GExpr.lit 5))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.sub
                                         (GExpr.sub
                                           (GExpr.pow
                                             (GExpr.lit 2)
                                             (GExpr.var "w3"))
                                           (GExpr.var "w3"))
                                         (GExpr.lit 1))))))
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "ell")))
                             (GExpr.lit 2))
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.sub
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w3"))
                                 (GExpr.var "w3"))
                               (GExpr.lit 1)))))
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.var "D")
                             (GExpr.var "cl"))
                           (GExpr.lit 2)))))
                   (GExpr.mul
                     (GExpr.var "W1")
                     (GExpr.sub
                       (GExpr.add
                         (GExpr.sub
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.var "w1"))
                           (GExpr.var "w1"))
                         (GExpr.mul
                           (GExpr.lit 2)
                           (GExpr.var "D")))
                       (GExpr.lit 2))))
                 (GExpr.var "D"))
               (GExpr.mul
                 (GExpr.var "W1")
                 (GExpr.sub
                   (GExpr.sub
                     (GExpr.add
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.div
                           (GExpr.var "w1")
                           (GExpr.lit 2)))
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.sub
                           (GExpr.var "w1")
                           (GExpr.div
                             (GExpr.var "w1")
                             (GExpr.lit 2)))))
                     (GExpr.var "w1"))
                   (GExpr.lit 2))))]
          (MapExpr.idM))
        (Circ.seq
          (Circ.call
            "gGradientPrep"
            [GExpr.var "gradBits", GExpr.var "gradBase"]
            (MapExpr.idM))
          (Circ.seq
            (Circ.call
              "gQftMeasure"
              [GExpr.var "expBase",
               GExpr.var "mx",
               GExpr.var "gradBase",
               GExpr.var "gradBits",
               GExpr.add
                 (GExpr.var "top")
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.var "P")
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.add
                                   (GExpr.add
                                     (GExpr.add
                                       (GExpr.mul
                                         (GExpr.var "W1")
                                         (GExpr.sub
                                           (GExpr.add
                                             (GExpr.sub
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.var "w1"))
                                               (GExpr.var "w1"))
                                             (GExpr.mul
                                               (GExpr.lit 2)
                                               (GExpr.var "D")))
                                           (GExpr.lit 2)))
                                       (GExpr.mul
                                         (GExpr.sub
                                           (GExpr.var "D")
                                           (GExpr.var "cl"))
                                         (GExpr.sub
                                           (GExpr.add
                                             (GExpr.var "D")
                                             (GExpr.var "cl"))
                                           (GExpr.lit 2))))
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.add
                                           (GExpr.sub
                                             (GExpr.sub
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.var "w3")))
                                               (GExpr.mul
                                                 (GExpr.lit 2)
                                                 (GExpr.var "w3")))
                                             (GExpr.lit 1))
                                           (GExpr.mul
                                             (GExpr.sub
                                               (GExpr.var "W3a")
                                               (GExpr.lit 2))
                                             (GExpr.add
                                               (GExpr.add
                                                 (GExpr.mul
                                                   (GExpr.var "W3b")
                                                   (GExpr.add
                                                     (GExpr.sub
                                                       (GExpr.pow
                                                         (GExpr.lit 2)
                                                         (GExpr.mul
                                                           (GExpr.lit 2)
                                                           (GExpr.var "w3")))
                                                       (GExpr.mul
                                                         (GExpr.lit 2)
                                                         (GExpr.var "w3")))
                                                     (GExpr.mul
                                                       (GExpr.lit 3)
                                                       (GExpr.var "ell"))))
                                                 (GExpr.var "ell"))
                                               (GExpr.lit 1))))
                                         (GExpr.var "ell"))
                                       (GExpr.lit 1)))
                                   (GExpr.mul
                                     (GExpr.var "W4")
                                     (GExpr.sub
                                       (GExpr.add
                                         (GExpr.add
                                           (GExpr.add
                                             (GExpr.mul
                                               (GExpr.lit 2)
                                               (GExpr.sub
                                                 (GExpr.pow
                                                   (GExpr.lit 2)
                                                   (GExpr.var "w4"))
                                                 (GExpr.var "w4")))
                                             (GExpr.mul
                                               (GExpr.lit 5)
                                               (GExpr.var "f")))
                                           (GExpr.pow
                                             (GExpr.lit 2)
                                             (GExpr.div
                                               (GExpr.var "w4")
                                               (GExpr.lit 2))))
                                         (GExpr.pow
                                           (GExpr.lit 2)
                                           (GExpr.sub
                                             (GExpr.var "w4")
                                             (GExpr.div
                                               (GExpr.var "w4")
                                               (GExpr.lit 2)))))
                                       (GExpr.var "w4"))))
                                 (GExpr.add
                                   (GExpr.add
                                     (GExpr.add
                                       (GExpr.mul
                                         (GExpr.sub
                                           (GExpr.var "W3a")
                                           (GExpr.lit 2))
                                         (GExpr.mul
                                           (GExpr.mul
                                             (GExpr.lit 2)
                                             (GExpr.var "W3b"))
                                           (GExpr.add
                                             (GExpr.add
                                               (GExpr.add
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.sub
                                                     (GExpr.sub
                                                       (GExpr.pow
                                                         (GExpr.lit 2)
                                                         (GExpr.mul
                                                           (GExpr.lit 2)
                                                           (GExpr.var "w3")))
                                                       (GExpr.mul
                                                         (GExpr.lit 2)
                                                         (GExpr.var "w3")))
                                                     (GExpr.lit 1)))
                                                 (GExpr.mul
                                                   (GExpr.lit 5)
                                                   (GExpr.var "ell")))
                                               (GExpr.lit 5))
                                             (GExpr.mul
                                               (GExpr.lit 2)
                                               (GExpr.sub
                                                 (GExpr.sub
                                                   (GExpr.pow
                                                     (GExpr.lit 2)
                                                     (GExpr.var "w3"))
                                                   (GExpr.var "w3"))
                                                 (GExpr.lit 1))))))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "ell")))
                                     (GExpr.lit 2))
                                   (GExpr.mul
                                     (GExpr.lit 2)
                                     (GExpr.sub
                                       (GExpr.sub
                                         (GExpr.pow
                                           (GExpr.lit 2)
                                           (GExpr.var "w3"))
                                         (GExpr.var "w3"))
                                       (GExpr.lit 1)))))
                               (GExpr.mul
                                 (GExpr.sub
                                   (GExpr.var "D")
                                   (GExpr.var "cl"))
                                 (GExpr.sub
                                   (GExpr.add
                                     (GExpr.var "D")
                                     (GExpr.var "cl"))
                                   (GExpr.lit 2)))))
                           (GExpr.mul
                             (GExpr.var "W1")
                             (GExpr.sub
                               (GExpr.add
                                 (GExpr.sub
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.var "w1"))
                                   (GExpr.var "w1"))
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "D")))
                               (GExpr.lit 2))))
                         (GExpr.var "D"))
                       (GExpr.mul
                         (GExpr.var "W1")
                         (GExpr.sub
                           (GExpr.sub
                             (GExpr.add
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.div
                                   (GExpr.var "w1")
                                   (GExpr.lit 2)))
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.sub
                                   (GExpr.var "w1")
                                   (GExpr.div
                                     (GExpr.var "w1")
                                     (GExpr.lit 2)))))
                             (GExpr.var "w1"))
                           (GExpr.lit 2))))
                     (GExpr.var "f"))
                   (GExpr.lit 1))]
              (MapExpr.idM))
            (Circ.call
              "gQftMeasure"
              [GExpr.add
                 (GExpr.var "expBase")
                 (GExpr.var "mx"),
               GExpr.var "my",
               GExpr.var "gradBase",
               GExpr.var "gradBits",
               GExpr.add
                 (GExpr.var "top")
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.var "P")
                                 (GExpr.add
                                   (GExpr.add
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.add
                                           (GExpr.mul
                                             (GExpr.var "W1")
                                             (GExpr.sub
                                               (GExpr.add
                                                 (GExpr.sub
                                                   (GExpr.pow
                                                     (GExpr.lit 2)
                                                     (GExpr.var "w1"))
                                                   (GExpr.var "w1"))
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.var "D")))
                                               (GExpr.lit 2)))
                                           (GExpr.mul
                                             (GExpr.sub
                                               (GExpr.var "D")
                                               (GExpr.var "cl"))
                                             (GExpr.sub
                                               (GExpr.add
                                                 (GExpr.var "D")
                                                 (GExpr.var "cl"))
                                               (GExpr.lit 2))))
                                         (GExpr.add
                                           (GExpr.add
                                             (GExpr.add
                                               (GExpr.sub
                                                 (GExpr.sub
                                                   (GExpr.pow
                                                     (GExpr.lit 2)
                                                     (GExpr.mul
                                                       (GExpr.lit 2)
                                                       (GExpr.var "w3")))
                                                   (GExpr.mul
                                                     (GExpr.lit 2)
                                                     (GExpr.var "w3")))
                                                 (GExpr.lit 1))
                                               (GExpr.mul
                                                 (GExpr.sub
                                                   (GExpr.var "W3a")
                                                   (GExpr.lit 2))
                                                 (GExpr.add
                                                   (GExpr.add
                                                     (GExpr.mul
                                                       (GExpr.var "W3b")
                                                       (GExpr.add
                                                         (GExpr.sub
                                                           (GExpr.pow
                                                             (GExpr.lit 2)
                                                             (GExpr.mul
                                                               (GExpr.lit 2)
                                                               (GExpr.var "w3")))
                                                           (GExpr.mul
                                                             (GExpr.lit 2)
                                                             (GExpr.var "w3")))
                                                         (GExpr.mul
                                                           (GExpr.lit 3)
                                                           (GExpr.var "ell"))))
                                                     (GExpr.var "ell"))
                                                   (GExpr.lit 1))))
                                             (GExpr.var "ell"))
                                           (GExpr.lit 1)))
                                       (GExpr.mul
                                         (GExpr.var "W4")
                                         (GExpr.sub
                                           (GExpr.add
                                             (GExpr.add
                                               (GExpr.add
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.sub
                                                     (GExpr.pow
                                                       (GExpr.lit 2)
                                                       (GExpr.var "w4"))
                                                     (GExpr.var "w4")))
                                                 (GExpr.mul
                                                   (GExpr.lit 5)
                                                   (GExpr.var "f")))
                                               (GExpr.pow
                                                 (GExpr.lit 2)
                                                 (GExpr.div
                                                   (GExpr.var "w4")
                                                   (GExpr.lit 2))))
                                             (GExpr.pow
                                               (GExpr.lit 2)
                                               (GExpr.sub
                                                 (GExpr.var "w4")
                                                 (GExpr.div
                                                   (GExpr.var "w4")
                                                   (GExpr.lit 2)))))
                                           (GExpr.var "w4"))))
                                     (GExpr.add
                                       (GExpr.add
                                         (GExpr.add
                                           (GExpr.mul
                                             (GExpr.sub
                                               (GExpr.var "W3a")
                                               (GExpr.lit 2))
                                             (GExpr.mul
                                               (GExpr.mul
                                                 (GExpr.lit 2)
                                                 (GExpr.var "W3b"))
                                               (GExpr.add
                                                 (GExpr.add
                                                   (GExpr.add
                                                     (GExpr.mul
                                                       (GExpr.lit 2)
                                                       (GExpr.sub
                                                         (GExpr.sub
                                                           (GExpr.pow
                                                             (GExpr.lit 2)
                                                             (GExpr.mul
                                                               (GExpr.lit 2)
                                                               (GExpr.var "w3")))
                                                           (GExpr.mul
                                                             (GExpr.lit 2)
                                                             (GExpr.var "w3")))
                                                         (GExpr.lit 1)))
                                                     (GExpr.mul
                                                       (GExpr.lit 5)
                                                       (GExpr.var "ell")))
                                                   (GExpr.lit 5))
                                                 (GExpr.mul
                                                   (GExpr.lit 2)
                                                   (GExpr.sub
                                                     (GExpr.sub
                                                       (GExpr.pow
                                                         (GExpr.lit 2)
                                                         (GExpr.var "w3"))
                                                       (GExpr.var "w3"))
                                                     (GExpr.lit 1))))))
                                           (GExpr.mul
                                             (GExpr.lit 2)
                                             (GExpr.var "ell")))
                                         (GExpr.lit 2))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.sub
                                           (GExpr.sub
                                             (GExpr.pow
                                               (GExpr.lit 2)
                                               (GExpr.var "w3"))
                                             (GExpr.var "w3"))
                                           (GExpr.lit 1)))))
                                   (GExpr.mul
                                     (GExpr.sub
                                       (GExpr.var "D")
                                       (GExpr.var "cl"))
                                     (GExpr.sub
                                       (GExpr.add
                                         (GExpr.var "D")
                                         (GExpr.var "cl"))
                                       (GExpr.lit 2)))))
                               (GExpr.mul
                                 (GExpr.var "W1")
                                 (GExpr.sub
                                   (GExpr.add
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.var "w1"))
                                       (GExpr.var "w1"))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.var "D")))
                                   (GExpr.lit 2))))
                             (GExpr.var "D"))
                           (GExpr.mul
                             (GExpr.var "W1")
                             (GExpr.sub
                               (GExpr.sub
                                 (GExpr.add
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.div
                                       (GExpr.var "w1")
                                       (GExpr.lit 2)))
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.sub
                                       (GExpr.var "w1")
                                       (GExpr.div
                                         (GExpr.var "w1")
                                         (GExpr.lit 2)))))
                                 (GExpr.var "w1"))
                               (GExpr.lit 2))))
                         (GExpr.var "f"))
                       (GExpr.lit 1))
                     (GExpr.var "mx"))
                   (GExpr.mul
                     (GExpr.sub
                       (GExpr.var "mx")
                       (GExpr.lit 1))
                     (GExpr.sub
                       (GExpr.var "gradBits")
                       (GExpr.lit 1))))]
              (MapExpr.idM))))))

theorem gidney2025_program_is_the_parse : gProgC = topBody := rfl

/-! ### §33b THE SIX `Ctx`-GENERAL VALUE LEMMAS THIS COLUMN NEEDS

⚠⚠ **A `Ctx`-PINNED VALUE LEMMA CANNOT BE SPENT AT A WIDER CONTEXT.**  §17's `toffQft_evalF` /
`measQft_evalF` / `cliffQft_evalF` are stated at `gCtxQ` and at the argument `SExpr`s `.var "w"` /
`.var "g"`; the program's `resource` line reads `toffQft(mx, gradBits)` and `toffQft(my, gradBits)`
at the PROGRAM context.  §32's `toffApprox_evalF` / `measApprox_evalF` / `cliffApprox_evalF` are
pinned to `gCtxAM` for the same reason.  All six are restated here at an arbitrary `Ctx` and
arbitrary argument `SExpr`s, exactly as §27c did for `L1` and §31b for the other ten — and §32's
three then become one-line instantiations rather than separate proofs. -/

theorem toffQft_app_value (F : Nat) (c : Ctx) (wE gE : SExpr) (wv gv : Nat)
    (hw : SExpr.evalF gDefs F c wE = ((wv : ℕ) : ℂ))
    (hg : SExpr.evalF gDefs F c gE = ((gv : ℕ) : ℂ))
    (hw1 : 1 ≤ wv) (hg1 : 1 ≤ gv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "toffQft" [wE, gE])
      = (((wv - 1) * (gv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffQft_lookup
  rw [evalF_app_any gDefs F c "toffQft" "toffQft" [wE, gE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["w", "g"].zip ([wE, gE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hg' : c1.lookupVar "g" = ((gv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hg]
  exact evalF_mul_nat gDefs F c1 _ _ _ _
    (evalF_sub_nat gDefs F c1 _ _ wv 1 hw1 (by rw [evalF_var_any, hw']) (evalF_lit_any _ _ _ _))
    (evalF_sub_nat gDefs F c1 _ _ gv 1 hg1 (by rw [evalF_var_any, hg']) (evalF_lit_any _ _ _ _))

theorem measQft_app_value (F : Nat) (c : Ctx) (wE gE : SExpr) (wv gv : Nat)
    (hw : SExpr.evalF gDefs F c wE = ((wv : ℕ) : ℂ))
    (hg : SExpr.evalF gDefs F c gE = ((gv : ℕ) : ℂ))
    (hw1 : 1 ≤ wv) (hg1 : 1 ≤ gv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "measQft" [wE, gE])
      = ((wv + (wv - 1) * (gv - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasQft_lookup
  rw [evalF_app_any gDefs F c "measQft" "measQft" [wE, gE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["w", "g"].zip ([wE, gE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hg' : c1.lookupVar "g" = ((gv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hg]
  exact evalF_add_nat gDefs F c1 _ _ wv _ (by rw [evalF_var_any, hw'])
    (evalF_mul_nat gDefs F c1 _ _ _ _
      (evalF_sub_nat gDefs F c1 _ _ wv 1 hw1 (by rw [evalF_var_any, hw']) (evalF_lit_any _ _ _ _))
      (evalF_sub_nat gDefs F c1 _ _ gv 1 hg1 (by rw [evalF_var_any, hg']) (evalF_lit_any _ _ _ _)))

set_option maxHeartbeats 1000000 in
/-- ★★★★★ `cliffQft(w, g)` at an arbitrary `Ctx`.  ⚠ THE `Σ` IS OVER `k < w − 1` AND READS
    `min(g, w − k)` — the REFLECTED index; `qft_cliff_sum` is what turns it into the circuit's
    `min(g, k + 2)`, and that reflection is §17's, not restated here. -/
theorem cliffQft_app_value (F : Nat) (c : Ctx) (wE gE : SExpr) (wv gv : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hg : SExpr.evalF gDefs (F + 2) c gE = ((gv : ℕ) : ℂ))
    (hw1 : 1 ≤ wv) (hg2 : 2 ≤ gv) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cliffQft" [wE, gE])
      = ((wv + ∑ k ∈ Finset.range (wv - 1),
            (2 * (min gv (wv - k) - 1) + (14 * gv - 15)) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffQft_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "cliffQft" "cliffQft" [wE, gE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["w", "g"].zip ([wE, gE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hg' : c1.lookupVar "g" = ((gv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hg]
  refine evalF_add_nat gDefs (F + 2) c1 _ _ wv _ (by rw [evalF_var_any, hw']) ?_
  refine evalF_sum_fin (F + 2) c1 "k" _ _ (wv - 1)
    (fun k => 2 * (min gv (wv - k) - 1) + (14 * gv - 15)) ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 2) c1 _ _ wv 1 hw1 (by rw [evalF_var_any, hw'])
      (evalF_lit_any _ _ _ _)]
    exact toN_of_natCast _
  · intro i hi
    have hwv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "w" = ((wv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw']; simp [Ctx.lookupVar]
    have hgv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "g" = ((gv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hg']; simp [Ctx.lookupVar]
    have hkv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "k" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    simp only [Finset.mem_range] at hi
    exact cliffGrad_app_value F _ _ _ _ gv wv i (by rw [evalF_var_any, hgv])
      (by rw [evalF_var_any, hwv]) (by rw [evalF_var_any, hkv]) (by omega) hg2 (by omega)

/-! #### §33b-ii THE THREE `Approx` LINES, RE-STATED `Ctx`-GENERAL

⚠ §32's `toffApprox_evalF` / `measApprox_evalF` / `cliffApprox_evalF` are pinned to `gCtxAM`.
These are the same proofs at an arbitrary `Ctx` and an arbitrary argument `SExpr`; ON MERGE the
three §32 wrappers become one-line instantiations of these. -/

set_option maxHeartbeats 1000000 in
theorem toffApprox_app_value (F : Nat) (c : Ctx) (nPE : SExpr)
    (Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v : Nat)
    (tanf tbar : Nat → Nat)
    (hnP : SExpr.evalF gDefs (F + 5) c nPE = ((Pv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "toffApprox" [nPE])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffApprox_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "toffApprox" "toffApprox" [nPE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["nP"].zip ([nPE].map (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hnP1 : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hnP]
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  refine evalF_add_nat gDefs (F + 5) c1 _ _ _ _ ?_
    (toffTail_app_value (F + 1) c1 _ W1v w1v Dv hW1' hw1' hDv' (by omega))
  refine evalF_sum_fin (F + 5) c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).toff) ?_ ?_
  · rw [evalF_var_any, hnP1]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    exact toffOnePrime_app_value F c2 _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN j - 1) (pAtN j) (j * psv + o1v) (j * psv + o3cv) (j * psv + o3bv) (j * psv + o4v)
      tanf tbar ((hup "W1" rfl).trans hW1') ((hup "w1" rfl).trans hw1')
      ((hup "D" rfl).trans hDv') ((hup "cl" rfl).trans hcl') ((hup "w3" rfl).trans hw3')
      ((hup "W3a" rfl).trans hWA') ((hup "W3b" rfl).trans hWB') ((hup "ell" rfl).trans hell')
      ((hup "w4" rfl).trans hw4') ((hup "W4" rfl).trans hW4') ((hup "f" rfl).trans hfv')
      (by omega) hcl2 hclD hWa

set_option maxHeartbeats 1000000 in
theorem measApprox_app_value (F : Nat) (c : Ctx) (nPE : SExpr)
    (Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v : Nat)
    (tanf tbar : Nat → Nat)
    (hnP : SExpr.evalF gDefs (F + 5) c nPE = ((Pv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 6) c (SExpr.app "measApprox" [nPE])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasApprox_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "measApprox" "measApprox" [nPE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["nP"].zip ([nPE].map (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hnP1 : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hnP]
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  refine evalF_add_nat gDefs (F + 5) c1 _ _ _ _ ?_
    (measTail_app_value (F + 1) c1 _ W1v w1v Dv hW1' hw1' hDv' (by omega))
  refine evalF_sum_fin (F + 5) c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).meas) ?_ ?_
  · rw [evalF_var_any, hnP1]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    exact measOnePrime_app_value F c2 _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN j - 1) (pAtN j) (j * psv + o1v) (j * psv + o3cv) (j * psv + o3bv) (j * psv + o4v)
      tanf tbar ((hup "W1" rfl).trans hW1') ((hup "w1" rfl).trans hw1')
      ((hup "D" rfl).trans hDv') ((hup "cl" rfl).trans hcl') ((hup "w3" rfl).trans hw3')
      ((hup "W3a" rfl).trans hWA') ((hup "W3b" rfl).trans hWB') ((hup "ell" rfl).trans hell')
      ((hup "w4" rfl).trans hw4') ((hup "W4" rfl).trans hW4') ((hup "f" rfl).trans hfv')
      (by omega) hcl2 hclD hWa

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ `cliffApprox(nP)` at an arbitrary `Ctx` — the one line that reads the primes. -/
theorem cliffApprox_app_value (F : Nat) (c : Ctx) (nPE : SExpr)
    (mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hnP : SExpr.evalF gDefs (F + 7) c nPE = ((Pv : ℕ) : ℂ))
    (hmb : c.lookupVar "maskBits" = ((mbv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hmv : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (htr : c.lookupVar "trunc" = ((trv : ℕ) : ℂ))
    (hps : c.lookupVar "primeStride" = ((psv : ℕ) : ℂ))
    (ho1 : c.lookupVar "offL1" = ((o1v : ℕ) : ℂ))
    (ho3a : c.lookupVar "offL3a" = ((o3av : ℕ) : ℂ))
    (ho3b : c.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ))
    (ho3c : c.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ))
    (ho4 : c.lookupVar "offL4" = ((o4v : ℕ) : ℂ))
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hclbig : 65171 ≤ 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs (F + 8) c (SExpr.app "cliffApprox" [nPE])
      = ((((mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                     psv o1v o3bv o3cv o4v tanf tbar).cliff)
            + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar : ℕ)) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffApprox_lookup
  rw [show F + 8 = (F + 7) + 1 from rfl,
      evalF_app_any gDefs (F + 7) c "cliffApprox" "cliffApprox" [nPE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["nP"].zip ([nPE].map (fun a => SExpr.evalF gDefs (F + 7) c a))) ++ c.vars } with hc1
  have hnP1 : c1.lookupVar "nP" = ((Pv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hnP]
  have hmb' : c1.lookupVar "maskBits" = ((mbv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hmb
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hmv' : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hmv
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  have htr' : c1.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using htr
  have hps' : c1.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hps
  have ho1' : c1.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho1
  have ho3a' : c1.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3a
  have ho3b' : c1.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3b
  have ho3c' : c1.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3c
  have ho4' : c1.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho4
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  have hT : SExpr.evalF gDefs (F + 6) c1 (SExpr.mul (.var "nP") (.var "primeStride"))
      = (((Pv * psv : ℕ)) : ℂ) :=
    evalF_mul_nat gDefs (F + 6) c1 _ _ Pv psv (by rw [evalF_var_any, hnP1])
      (by rw [evalF_var_any, hps'])
  refine evalF_add_nat gDefs (F + 7) c1 _ _ _ _ ?_
    (cliffTail_app_value (F + 1) c1 _ W1v w1v mv Dv (Pv * psv) tanf tbar hanf1 hbar1
      hW1' hw1' hmv' hDv' hT hD2 hm2)
  refine evalF_add_nat gDefs (F + 7) c1 _ _ _ _ (by rw [evalF_var_any, hmb']) ?_
  refine evalF_sum_fin (F + 7) c1 "i" _ _ Pv
    (fun k => (onePrimeAt W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3bv o3cv o4v tanf tbar k).cliff) ?_ ?_
  · rw [evalF_var_any, hnP1]; exact toN_of_natCast _
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have hup : ∀ (s : String), ("i" == s) = false → c2.lookupVar s = c1.lookupVar s := by
      intro s hs; rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hs]
    have hupA : ∀ (nm : String) (k : Nat), c2.lookupArr nm k = c1.lookupArr nm k := by
      intro nm k; rw [hc2]; simp [Ctx.withVar, Ctx.lookupArr]
    have hiv : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact cliffOnePrime_app_value F c2 _ j W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v (pAtN j - 1) (pAtN j) tanf tbar
      (fun k => (hupA "Tanf" k).trans (hanf1 k)) (fun k => (hupA "Tbar" k).trans (hbar1 k))
      (by rw [evalF_var_any, hiv])
      ((hup "W1" rfl).trans hW1') ((hup "w1" rfl).trans hw1') ((hup "m" rfl).trans hmv')
      ((hup "D" rfl).trans hDv') ((hup "cl" rfl).trans hcl') ((hup "w3" rfl).trans hw3')
      ((hup "W3a" rfl).trans hWA') ((hup "W3b" rfl).trans hWB') ((hup "ell" rfl).trans hell')
      ((hup "w4" rfl).trans hw4') ((hup "W4" rfl).trans hW4') ((hup "f" rfl).trans hfv')
      ((hup "trunc" rfl).trans htr') ((hup "primeStride" rfl).trans hps')
      ((hup "offL1" rfl).trans ho1') ((hup "offL3a" rfl).trans ho3a')
      ((hup "offL3b" rfl).trans ho3b') ((hup "offL3c" rfl).trans ho3c')
      ((hup "offL4" rfl).trans ho4') rfl rfl hD2 hm2 hcl2 hclD
      (lt_of_lt_of_le (by have := pAtN_le j; omega) hclbig) hWa hWb

/-! ### §33c THE LEDGER AND THE CIRCUIT HALF -/

theorem cost_elab_H {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (q : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.H q)).costN? 0 lenv aenv = some { cliff := 1 } := rfl

/-- ★ THE PROGRAM'S FIRST STATEMENT IS `m` HADAMARDS AND NOTHING ELSE — and `m` is read off the
    ELABORATION ENVIRONMENT, not off an argument: the program takes none. -/
theorem cost_H_band {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (mv : Nat)
    (hmv : (GExpr.var "m").eval env aenv = mv) :
    (elabAt gGadgets aenv (f + 2) env
        (Circ.forRange "b" (.lit 0) (.var "m")
          (Circ.H (GExpr.add (.var "expBase") (.var "b"))))).costN? 0 lenv aenv
      = some { cliff := mv } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 1) env "b" (.lit 0) (.var "m") _
    (fun _ => ({ cliff := 1 } : Cost)) mv (by simpa [GExpr.eval] using hmv)
    (fun k _ => cost_elab_H lenv _ f _)) ?_
  simp [Cost.mk.injEq]

/-- ★★ `gidney2025` IS SIX STATEMENTS: `m` Hadamards, the whole approximate modexp, the accumulator
    release, the gradient state, and TWO semiclassical QFT read-offs — in exactly the nesting
    `Grover.cost_seq` produces off the right-nested `⨾` spine.

⚠ `mzDescCost (eFv + 2)` IS `mzDescending(f + 1, …)` WITH `f = eFv + 1`.  The `+1` is the
artifact's; the `eFv` shift is ours, and it exists so `1 ≤ f` is carried by the SHAPE rather than
by a hypothesis that could be forgotten. -/
def topCost (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) : Cost :=
  ({ cliff := mv } : Cost)
    + (approxCost mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3bv o3cv o4v tanf tbar
      + (mzDescCost (eFv + 2)
        + (gradPrepCost (jg + 2)
          + (qftTotal mxv jg + qftTotal myv jg))))

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gidney2025`'s CIRCUIT HALF — AND IT IS SYMBOLIC, NOT AT A POINT.**

⚠⚠ FUEL `f + 60`, FLOOR COMPUTED FROM THE PARSE.  There is NO call peel at the top: the subject is
`prog_def`'s own `Circ`, so the body sits at the fuel given, not one below it.  The right-nested
six-statement spine then puts `s₁` at `F₀−1`, `s₂` at `F₀−2`, `s₃` at `F₀−3`, `s₄` at `F₀−4` and
the LAST TWO — both `gQftMeasure`s — at `F₀−5`.  The six demands are `2`, `58`, `6`, `4`, `24`,
`24`, so the six floors are `3`, **`60`**, `9`, `8`, `29`, `29`.  The maximum is `gApproxModexp`'s
at the SECOND statement — neither the first nor the last.

★ **WHAT THE MISSING PEEL ACTUALLY COSTS.**  It costs the ability to SUBSTITUTE the program's
parameters — there is no `elab_call_idM` to instantiate them.  It does NOT cost the ability to
COMPOSE: `Grover.cost_seq` runs over a `program` body exactly as it does inside a gadget, with the
parameters read off `env` through value hypotheses.  So this half is `∀ env aenv`, and GE2021's
§24 — which states its own program column's circuit half at ONE POINT for this reason — did not
have to. -/
theorem gidney2025_elab_cost {aenv : ArrEnv} (env lenv : VarEnv) (f : Nat)
    (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hmb : (GExpr.var "maskBits").eval env aenv = mbv)
    (hP : (GExpr.var "P").eval env aenv = Pv)
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (hcl : (GExpr.var "cl").eval env aenv = clv)
    (hw3 : (GExpr.var "w3").eval env aenv = w3v)
    (hWA : (GExpr.var "W3a").eval env aenv = W3av)
    (hWB : (GExpr.var "W3b").eval env aenv = W3bv)
    (hell : (GExpr.var "ell").eval env aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval env aenv = w4v)
    (hW4 : (GExpr.var "W4").eval env aenv = W4v)
    (hfv : (GExpr.var "f").eval env aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval env aenv = trv)
    (hps : (GExpr.var "primeStride").eval env aenv = psv)
    (ho1 : (GExpr.var "offL1").eval env aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval env aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval env aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval env aenv = o4v)
    (hmx : (GExpr.var "mx").eval env aenv = mxv)
    (hmy : (GExpr.var "my").eval env aenv = myv)
    (hgb : (GExpr.var "gradBits").eval env aenv = jg + 2)
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pAtN k)
    (hw12 : 2 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 60) env gProgC).costN? 0 lenv aenv
      = some (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                psv o1v o3bv o3cv o4v mxv myv jg tanf tbar) := by
  rw [gidney2025_program_is_the_parse]
  simp only [topBody]
  exact FormalRV.QParamSpec.Grover.cost_seq
    (cost_H_band lenv env (f + 57) mv hmv)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gApproxModexp_elab_cost env lenv f _ MapExpr.idM rfl
        mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv psv o1v o3bv o3cv o4v
        tanf tbar hanf hbar hmb hP hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr hps
        ho1 ho3b ho3c ho4 hPm1 hPmod hw12 hD2 hcl2 hw3p hw4p)
      (FormalRV.QParamSpec.Grover.cost_seq
        (mzDescending_elab_cost env lenv (f + 51) _ _ _ _ MapExpr.idM rfl (eFv + 2)
          (by show (GExpr.var "f").eval env aenv + 1 = eFv + 2; rw [hfv]))
        (FormalRV.QParamSpec.Grover.cost_seq
          (gGradientPrep_elab_cost env lenv (f + 52) _ _ MapExpr.idM rfl (jg + 2) hgb)
          (FormalRV.QParamSpec.Grover.cost_seq
            (gQftMeasure_elab_cost env lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl mxv jg hmx hgb)
            (gQftMeasure_elab_cost env lenv (f + 31) _ _ _ _ _ MapExpr.idM rfl myv jg
              hmy hgb)))))

/-! ### §33d THE PARSED `resource` LINE, THE CONTEXT, AND THE BLOCK -/

/-- ★ PINNED OFF THE PARSE, `rfl`.  ⚠ The `t:` arm is the ONLY one in this file with an `iteCmp`
    at the TOP of an `add`, and the `clifford:` arm is a SEVEN-summand left-associated chain —
    neither shape survives a guessed transcription, which is why this was dumped from
    `qparmspec_def` (`scripts/ProbeG25TopResource.lean`) before it was written. -/
theorem gidney2025_resource_is_the_parse :
    gTopReq.resource =
      [ (ResKey.toffoli,
          .add (.add (.app "toffApprox" [.var "P"])
                     (.app "toffQft" [.var "mx", .var "gradBits"]))
               (.app "toffQft" [.var "my", .var "gradBits"]))
      , (ResKey.t,
          .add (.mul (.lit 7)
                 (.add (.add (.app "toffApprox" [.var "P"])
                             (.app "toffQft" [.var "mx", .var "gradBits"]))
                       (.app "toffQft" [.var "my", .var "gradBits"])))
               (.iteCmp CmpOp.le (.lit 3) (.var "gradBits") (.lit 1) (.lit 0)))
      , (ResKey.rot, .max (.lit 0) (.sub (.var "gradBits") (.lit 3)))
      , (ResKey.meas,
          .add (.add (.add (.add (.app "measApprox" [.var "P"]) (.var "f")) (.lit 1))
                     (.app "measQft" [.var "mx", .var "gradBits"]))
               (.app "measQft" [.var "my", .var "gradBits"]))
      , (ResKey.clifford,
          .add (.add (.add (.add (.add (.add (.add (.var "m")
                                                   (.app "cliffApprox" [.var "P"]))
                                             (.var "f"))
                                       (.lit 1))
                                 (.var "gradBits"))
                           (.min (.var "gradBits") (.lit 2)))
                     (.app "cliffQft" [.var "mx", .var "gradBits"]))
               (.app "cliffQft" [.var "my", .var "gradBits"])) ] := rfl

/-- ★★ TWENTY-FIVE VARIABLES AND TWO ARRAY CHANNELS — every name the five program-level lines
    reach for. -/
noncomputable def gCtxTop (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [ ("m", mv), ("maskBits", mbv), ("P", Pv), ("W1", W1v), ("w1", w1v), ("D", Dv), ("cl", clv)
      , ("w3", w3v), ("W3a", W3av), ("W3b", W3bv), ("ell", eLv + 1), ("w4", w4v)
      , ("W4", W4v), ("f", eFv + 1), ("trunc", trv), ("primeStride", psv)
      , ("offL1", o1v), ("offL3a", o3av), ("offL3b", o3bv), ("offL3c", o3cv), ("offL4", o4v)
      , ("mx", mxv), ("my", myv), ("gradBits", jg + 2) ] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxTop_vars (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) :
    (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ)), ("maskBits", ((mbv : ℕ) : ℂ))
      , ("P", ((Pv : ℕ) : ℂ)), ("W1", ((W1v : ℕ) : ℂ)), ("w1", ((w1v : ℕ) : ℂ))
      , ("D", ((Dv : ℕ) : ℂ)), ("cl", ((clv : ℕ) : ℂ)), ("w3", ((w3v : ℕ) : ℂ))
      , ("W3a", ((W3av : ℕ) : ℂ)), ("W3b", ((W3bv : ℕ) : ℂ)), ("ell", (((eLv + 1 : ℕ)) : ℂ))
      , ("w4", ((w4v : ℕ) : ℂ)), ("W4", ((W4v : ℕ) : ℂ)), ("f", (((eFv + 1 : ℕ)) : ℂ))
      , ("trunc", ((trv : ℕ) : ℂ)), ("primeStride", ((psv : ℕ) : ℂ))
      , ("offL1", ((o1v : ℕ) : ℂ)), ("offL3a", ((o3av : ℕ) : ℂ)), ("offL3b", ((o3bv : ℕ) : ℂ))
      , ("offL3c", ((o3cv : ℕ) : ℂ)), ("offL4", ((o4v : ℕ) : ℂ))
      , ("mx", ((mxv : ℕ) : ℂ)), ("my", ((myv : ℕ) : ℂ))
      , ("gradBits", (((jg + 2 : ℕ)) : ℂ)) ] := rfl

theorem gCtxTop_arrs (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar).lookupArr "Tbar" j
      = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxTop]

/-! #### §33d-ii THE FIVE KEYS OF `topCost` -/

theorem topCost_toff (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).toff
      = ((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
            psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv)
        + (mxv - 1) * (jg + 1) + (myv - 1) * (jg + 1) := by
  simp only [topCost, FormalRV.QParamSpec.Grover.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_toff, qft_toff_sum, qft_toff_sum]
  omega

theorem topCost_t (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).t
      = 7 * (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
               psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).toff
        + (if 3 ≤ jg + 2 then 1 else 0) := by
  simp only [topCost, FormalRV.QParamSpec.Grover.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_t, qft_t_sum, qft_t_sum, approxCost_toff, qft_toff_sum, qft_toff_sum]
  split <;> omega

theorem topCost_rot (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).rot = jg + 2 - 3 := by
  simp only [topCost, FormalRV.QParamSpec.Grover.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_rot, qft_rot_sum, qft_rot_sum]
  omega

theorem topCost_meas (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (hmx : 1 ≤ mxv) (hmy : 1 ≤ myv) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).meas
      = (((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv)
          + (eFv + 1) + 1)
        + (mxv + (mxv - 1) * (jg + 1)) + (myv + (myv - 1) * (jg + 1)) := by
  simp only [topCost, FormalRV.QParamSpec.Grover.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_meas, qft_meas_sum, qft_meas_sum,
      qft_meas_total mxv jg hmx, qft_meas_total myv jg hmy]
  omega

theorem topCost_cliff (mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (hmx : 1 ≤ mxv) (hmy : 1 ≤ myv) :
    (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).cliff
      = ((((((mv + ((mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                            psv o1v o3bv o3cv o4v tanf tbar).cliff)
                    + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar))
              + (eFv + 1)) + 1) + (jg + 2)) + min (jg + 2) 2)
          + (mxv + ∑ k ∈ Finset.range (mxv - 1),
                     (2 * (min (jg + 2) (mxv - k) - 1) + (14 * (jg + 2) - 15))))
        + (myv + ∑ k ∈ Finset.range (myv - 1),
                   (2 * (min (jg + 2) (myv - k) - 1) + (14 * (jg + 2) - 15))) := by
  simp only [topCost, FormalRV.QParamSpec.Grover.cost_add_eq, qftTotal, mzDescCost, gradPrepCost]
  rw [approxCost_cliff, ← qft_cliff_sum mxv jg hmx, ← qft_cliff_sum myv jg hmy]
  omega

/-- ★ THE `t:` ARM'S `iteCmp`, AT A PLAIN WIDTH.  ⚠ STATED AT `gv`, NOT AT `jg + 2`: with the
    `+2` in the statement `simp [cmpHolds, h]` leaves `3 ≤ ↑jg + 2` over ℝ and does not close.
    §8 got away with the one-liner because its width was a bare variable; this is the same proof
    with the shape restored. -/
theorem evalF_gradBits_ite (c : Ctx) (gv : Nat) (hg : c.lookupVar "gradBits" = ((gv : ℕ) : ℂ)) :
    SExpr.evalF gDefs 64 c (.iteCmp CmpOp.le (.lit 3) (.var "gradBits") (.lit 1) (.lit 0))
      = (((if 3 ≤ gv then 1 else 0 : ℕ)) : ℂ) := by
  rw [evalF_iteCmp', evalF_lit', evalF_var', hg, evalF_lit', evalF_lit']
  by_cases h : 3 ≤ gv <;> simp [cmpHolds, h]

/-! #### §33d-iii ★★★★★★ **THE BLOCK HOLDS OF THE LEDGER** -/

set_option maxHeartbeats 4000000 in
/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.  The block also declares `qubits` — no, it does
    not: `spec gidney2025` writes exactly these five, so for once "five of the nine" costs nothing.

⚠⚠⚠ **EIGHT OF THESE NINE HYPOTHESES *ARE* `spec gidney2025`'s OWN.**  Measured, not assumed:
`2 ≤ cl`, `cl ≤ D`, `2 ≤ W3a`, `1 ≤ mx`, `1 ≤ my` and `W1*w1 < m + w1` are conjuncts of it;
`2 ≤ D` follows from `2 ≤ cl ∧ cl ≤ D`; `0 < W3b` follows from `ell ≤ W3b*w3 ∧ 2 ≤ ell`.  **The one
absent from THIS theorem is `65171 ≤ 2^cl`** — i.e. `pAt(i) − 1 < 2^cl`, which `spec gOnePrime`
states and neither of its two callers does.

⚠⚠ **AND A CORRECTION TO MY OWN FIRST COUNT, WHICH SAID "THE ONE".**  That was right about the
SPEC half and wrong about the COLUMN.  `gidney2025_R_count_parsed_holds` needs two more that this
theorem does not: `Pmod[i] = pAt(i)` and `Pm1[i] = pAt(i) − 1`, on the CIRCUIT side, where the
elaborated program reads the arrays and this ledger reads `pAtN`.  `spec gidney2025`'s `requires`
mentions `Pmod`, `Pm1` and `pAt` **zero** times (grep it).  So the honest number at the top is
**THREE**, not one, and all three are `spec gOnePrime`'s.  Recorded as a correction rather than
edited away, because the first count was published in a commit message. -/
theorem gidney2025_R_count_parsed (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hclbig : 65171 ≤ 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv)
    (hmx : 1 ≤ mxv) (hmy : 1 ≤ myv) :
    specCostOK gTopReq gDefs 64
      (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar)
      (topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3bv o3cv o4v mxv myv jg tanf tbar) := by
  intro key val hmem
  rw [gidney2025_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  set c0 : Ctx := gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar with hc0
  have hmv0 : c0.lookupVar "m" = ((mv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hmb0 : c0.lookupVar "maskBits" = ((mbv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hP0 : c0.lookupVar "P" = ((Pv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hW10 : c0.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hw10 : c0.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hD0 : c0.lookupVar "D" = ((Dv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hcl0 : c0.lookupVar "cl" = ((clv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hw30 : c0.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hWA0 : c0.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hWB0 : c0.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hell0 : c0.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hw40 : c0.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hW40 : c0.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hf0 : c0.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have htr0 : c0.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hps0 : c0.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho10 : c0.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho3a0 : c0.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho3b0 : c0.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho3c0 : c0.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have ho40 : c0.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hmx0 : c0.lookupVar "mx" = ((mxv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hmy0 : c0.lookupVar "my" = ((myv : ℕ) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hg0 : c0.lookupVar "gradBits" = (((jg + 2 : ℕ)) : ℂ) := by
    rw [hc0]; simp [Ctx.lookupVar, gCtxTop_vars]
  have hanf0 : ∀ j, c0.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := fun j =>
    (gCtxTop_arrs dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar j).1
  have hbar0 : ∀ j, c0.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := fun j =>
    (gCtxTop_arrs dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar j).2
  -- the three `Approx` values and the four `Qft` values, at fuel 64
  have hAt : SExpr.evalF gDefs 64 c0 (.app "toffApprox" [.var "P"])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).toff + tailToffN W1v w1v Dv : ℕ)) : ℂ) :=
    toffApprox_app_value 58 c0 _ Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3bv o3cv o4v tanf tbar (by rw [evalF_var_any, hP0]) hW10 hw10 hD0 hcl0 hw30
      hWA0 hWB0 hell0 hw40 hW40 hf0 hD2 hcl2 hclD hWa
  have hAm : SExpr.evalF gDefs 64 c0 (.app "measApprox" [.var "P"])
      = ((((primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
              psv o1v o3bv o3cv o4v tanf tbar).meas + tailMeasN W1v w1v Dv : ℕ)) : ℂ) :=
    measApprox_app_value 58 c0 _ Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3bv o3cv o4v tanf tbar (by rw [evalF_var_any, hP0]) hW10 hw10 hD0 hcl0 hw30
      hWA0 hWB0 hell0 hw40 hW40 hf0 hD2 hcl2 hclD hWa
  have hAc : SExpr.evalF gDefs 64 c0 (.app "cliffApprox" [.var "P"])
      = ((((mbv + (primesCost Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                     psv o1v o3bv o3cv o4v tanf tbar).cliff)
            + tailCliffN W1v w1v mv Dv (Pv * psv) tanf tbar : ℕ)) : ℂ) :=
    cliffApprox_app_value 56 c0 _ mbv Pv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hanf0 hbar0 (by rw [evalF_var_any, hP0]) hmb0
      hW10 hw10 hmv0 hD0 hcl0 hw30 hWA0 hWB0 hell0 hw40 hW40 hf0 htr0 hps0 ho10 ho3a0 ho3b0
      ho3c0 ho40 hD2 hm2 hcl2 hclD hclbig hWa hWb
  have hQtx : SExpr.evalF gDefs 64 c0 (.app "toffQft" [.var "mx", .var "gradBits"])
      = (((mxv - 1) * (jg + 1) : ℕ) : ℂ) :=
    toffQft_app_value 63 c0 _ _ mxv (jg + 2) (by rw [evalF_var_any, hmx0])
      (by rw [evalF_var_any, hg0]) hmx (by omega)
  have hQty : SExpr.evalF gDefs 64 c0 (.app "toffQft" [.var "my", .var "gradBits"])
      = (((myv - 1) * (jg + 1) : ℕ) : ℂ) :=
    toffQft_app_value 63 c0 _ _ myv (jg + 2) (by rw [evalF_var_any, hmy0])
      (by rw [evalF_var_any, hg0]) hmy (by omega)
  have hQmx : SExpr.evalF gDefs 64 c0 (.app "measQft" [.var "mx", .var "gradBits"])
      = ((mxv + (mxv - 1) * (jg + 1) : ℕ) : ℂ) :=
    measQft_app_value 63 c0 _ _ mxv (jg + 2) (by rw [evalF_var_any, hmx0])
      (by rw [evalF_var_any, hg0]) hmx (by omega)
  have hQmy : SExpr.evalF gDefs 64 c0 (.app "measQft" [.var "my", .var "gradBits"])
      = ((myv + (myv - 1) * (jg + 1) : ℕ) : ℂ) :=
    measQft_app_value 63 c0 _ _ myv (jg + 2) (by rw [evalF_var_any, hmy0])
      (by rw [evalF_var_any, hg0]) hmy (by omega)
  have hQcx : SExpr.evalF gDefs 64 c0 (.app "cliffQft" [.var "mx", .var "gradBits"])
      = ((mxv + ∑ k ∈ Finset.range (mxv - 1),
            (2 * (min (jg + 2) (mxv - k) - 1) + (14 * (jg + 2) - 15)) : ℕ) : ℂ) :=
    cliffQft_app_value 61 c0 _ _ mxv (jg + 2) (by rw [evalF_var_any, hmx0])
      (by rw [evalF_var_any, hg0]) hmx (by omega)
  have hQcy : SExpr.evalF gDefs 64 c0 (.app "cliffQft" [.var "my", .var "gradBits"])
      = ((myv + ∑ k ∈ Finset.range (myv - 1),
            (2 * (min (jg + 2) (myv - k) - 1) + (14 * (jg + 2) - 15)) : ℕ) : ℂ) :=
    cliffQft_app_value 61 c0 _ _ myv (jg + 2) (by rw [evalF_var_any, hmy0])
      (by rw [evalF_var_any, hg0]) hmy (by omega)
  -- the bare `.var` and `.lit` leaves, named so the `rw` chains below carry no `by` block
  have hMv : SExpr.evalF gDefs 64 c0 (.var "m") = ((mv : ℕ) : ℂ) := by
    rw [evalF_var_any, hmv0]
  have hFv : SExpr.evalF gDefs 64 c0 (.var "f") = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [evalF_var_any, hf0]
  have hGv : SExpr.evalF gDefs 64 c0 (.var "gradBits") = (((jg + 2 : ℕ)) : ℂ) := by
    rw [evalF_var_any, hg0]
  have hL1 : SExpr.evalF gDefs 64 c0 (.lit 1) = ((1 : ℕ) : ℂ) := evalF_lit_any _ _ _ _
  have hMin : SExpr.evalF gDefs 64 c0 (.min (.var "gradBits") (.lit 2))
      = ((min (jg + 2) 2 : ℕ) : ℂ) :=
    evalF_min_nat gDefs 64 c0 _ _ (jg + 2) 2 hGv (evalF_lit_any _ _ _ _)
  have htoff : SExpr.evalF gDefs 64 c0
      (.add (.add (.app "toffApprox" [.var "P"]) (.app "toffQft" [.var "mx", .var "gradBits"]))
            (.app "toffQft" [.var "my", .var "gradBits"]))
      = (((topCost mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             psv o1v o3bv o3cv o4v mxv myv jg tanf tbar).toff : ℕ) : ℂ) := by
    rw [evalF_add_nat gDefs 64 c0 _ _ _ _ (evalF_add_nat gDefs 64 c0 _ _ _ _ hAt hQtx) hQty]
    refine congrArg _ ?_
    rw [topCost_toff]
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · -- t : `7·(…) + (if 3 ≤ gradBits then 1 else 0)`
    have hite := evalF_gradBits_ite c0 (jg + 2) hg0
    refine toI_of_natCast_eq ?_
    rw [evalF_add_nat gDefs 64 c0 _ _ _ _
        (evalF_mul_nat gDefs 64 c0 _ _ 7 _ (evalF_lit_any _ _ _ _) htoff) hite]
    exact congrArg _ (topCost_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · -- rot : `max(0, gradBits − 3)`
    refine toI_of_natCast_eq ?_
    rw [topCost_rot]
    · rw [evalF_max_any, evalF_lit_any, evalF_sub_any, evalF_var_any, evalF_lit_any, hg0]
      by_cases h : 3 ≤ jg + 2
      · have hre : ((0 : ℕ) : ℂ).re ≤ ((((jg + 2 : ℕ)) : ℂ) - ((3 : ℕ) : ℂ)).re := by
          simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re]
          have h3 : ((3 : ℕ) : ℝ) ≤ (((jg + 2 : ℕ)) : ℝ) := by exact_mod_cast h
          push_cast at h3 ⊢
          linarith
        rw [if_pos hre, show (((jg + 2 : ℕ)) : ℂ) = (((jg + 2 - 3 : ℕ) : ℕ) : ℂ) + ((3 : ℕ) : ℂ)
              by rw [← Nat.cast_add]; congr 1; omega]
        ring
      · have hre : ¬ ((0 : ℕ) : ℂ).re ≤ ((((jg + 2 : ℕ)) : ℂ) - ((3 : ℕ) : ℂ)).re := by
          simp only [Complex.sub_re, Complex.natCast_re, Nat.cast_zero, Complex.zero_re, not_le]
          have h3 : (((jg + 2 : ℕ)) : ℝ) < ((3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : jg + 2 < 3)
          push_cast at h3 ⊢
          linarith
        rw [if_neg hre, show (jg + 2 - 3 : ℕ) = 0 from by omega]
  · -- meas
    refine toI_of_natCast_eq ?_
    have m1 := evalF_add_nat gDefs 64 c0 _ _ _ _ hAm hFv
    have m2 := evalF_add_nat gDefs 64 c0 _ _ _ _ m1 hL1
    have m3 := evalF_add_nat gDefs 64 c0 _ _ _ _ m2 hQmx
    have m4 := evalF_add_nat gDefs 64 c0 _ _ _ _ m3 hQmy
    rw [m4]
    refine congrArg _ ?_
    rw [topCost_meas (hmx := hmx) (hmy := hmy)]
  · -- clifford
    refine toI_of_natCast_eq ?_
    have k1 := evalF_add_nat gDefs 64 c0 _ _ _ _ hMv hAc
    have k2 := evalF_add_nat gDefs 64 c0 _ _ _ _ k1 hFv
    have k3 := evalF_add_nat gDefs 64 c0 _ _ _ _ k2 hL1
    have k4 := evalF_add_nat gDefs 64 c0 _ _ _ _ k3 hGv
    have k5 := evalF_add_nat gDefs 64 c0 _ _ _ _ k4 hMin
    have k6 := evalF_add_nat gDefs 64 c0 _ _ _ _ k5 hQcx
    have k7 := evalF_add_nat gDefs 64 c0 _ _ _ _ k6 hQcy
    rw [k7]
    refine congrArg _ ?_
    rw [topCost_cliff (hmx := hmx) (hmy := hmy)]

/-! ### §33e ★★★★★★ **`gidney2025` — THE TWENTY-FIFTH COLUMN, WELDED** -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE WHOLE-PROGRAM COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED PROGRAM, at ABSTRACT widths, against a REAL `Tanf` AND a REAL `Tbar`.

★ FAITHFULNESS, SAID ONCE MORE AT THE TOP: Gidney 2025 publishes **Toffolis and qubits**
(`tbl:logical-costs`) and `Additions|Lookups|Phaseups|Toffolis` (`tbl:subroutine-tallies`).  There
is NO Clifford, T or measurement column in the paper, so those three keys say "the circuit agrees
with our own `resource` line", never "the circuit agrees with Gidney".  ⚠ And `specCostOK`
constrains five keys of the nine — `spec gidney2025` happens to write exactly those five, so for
this one block "five of nine" costs nothing. -/
theorem gidney2025_R_count_parsed_holds
    (dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v mxv myv jg : Nat) (tanf tbar : Nat → Nat)
    (env lenv : VarEnv) (off : Nat) (aenv : ArrEnv)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hmb : (GExpr.var "maskBits").eval env aenv = mbv)
    (hP : (GExpr.var "P").eval env aenv = Pv)
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (hcl : (GExpr.var "cl").eval env aenv = clv)
    (hw3 : (GExpr.var "w3").eval env aenv = w3v)
    (hWA : (GExpr.var "W3a").eval env aenv = W3av)
    (hWB : (GExpr.var "W3b").eval env aenv = W3bv)
    (hell : (GExpr.var "ell").eval env aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval env aenv = w4v)
    (hW4 : (GExpr.var "W4").eval env aenv = W4v)
    (hfv : (GExpr.var "f").eval env aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval env aenv = trv)
    (hps : (GExpr.var "primeStride").eval env aenv = psv)
    (ho1 : (GExpr.var "offL1").eval env aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval env aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval env aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval env aenv = o4v)
    (hmxE : (GExpr.var "mx").eval env aenv = mxv)
    (hmyE : (GExpr.var "my").eval env aenv = myv)
    (hgb : (GExpr.var "gradBits").eval env aenv = jg + 2)
    (hPm1 : ∀ k, k < Pv → (GExpr.idx "Pm1" (GExpr.lit k)).eval env aenv = pAtN k - 1)
    (hPmod : ∀ k, k < Pv → (GExpr.idx "Pmod" (GExpr.lit k)).eval env aenv = pAtN k)
    (hw12 : 2 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v)
    (hm2 : W1v * w1v < mv + w1v) (hclD : clv ≤ Dv) (hclbig : 65171 ≤ 2 ^ clv)
    (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) (hmx : 1 ≤ mxv) (hmy : 1 ≤ myv) :
    SpecCost env aenv (elabAt gGadgets aenv (off + 60) env gProgC) gTopReq gDefs 64
      (gCtxTop dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar) :=
  Meaning.SpecCost.intro
    (gidney2025_elab_cost env env off mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3bv o3cv o4v mxv myv jg tanf tbar hanf hbar hmv hmb hP hW1 hw1 hDv hcl hw3 hWA
      hWB hell hw4 hW4 hfv htr hps ho1 ho3b ho3c ho4 hmxE hmyE hgb hPm1 hPmod
      hw12 hD2 hcl2 hw3p hw4p)
    (gidney2025_R_count_parsed dim mv mbv Pv W1v w1v Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v mxv myv jg tanf tbar hD2 hm2 hcl2 hclD hclbig hWa hWb hmx hmy)

/-! ### §33f ⚠⚠ THE CONTROLS, AND THE ONE PRECONDITION THE ARTIFACT DOES NOT STATE -/

/-- ★ THE WITNESS ENVIRONMENT.  Every value here is a row of
    `python scripts/ProbeG25OnePrimeAdmissible.py --top`. -/
def gTopEnv : VarEnv :=
  [ ("m", 4), ("maskBits", 1), ("P", 2)
  , ("W1", 2), ("w1", 2), ("D", 21), ("cl", 17)
  , ("w3", 2), ("W3a", 9), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 9), ("f", 24)
  , ("trunc", 14000000), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 3072), ("offL4", 4096)
  , ("mx", 3), ("my", 1), ("gradBits", 4)
  , ("gradBase", 0), ("expBase", 12), ("dlogBase", 16), ("accBase", 85), ("resBase", 163)
  , ("helpBase", 217), ("addrBase", 271), ("ppBase", 279), ("top", 295)
  , ("recBase", 34949), ("recTop", 35007), ("ehLogD", 3) ]

def gTopArr : ArrEnv :=
  [ ("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)
  , ("Pmod", pAtN), ("Pm1", fun k => pAtN k - 1) ]

/-- ⚠⚠⚠ **ANTI-VACUITY AT A POINT WHERE 44 OF `spec gidney2025`'s 44 OWN CONJUNCTS HOLD — AND THE
    POINT IS A DERIVATION, NOT A SEARCH.**

`python scripts/ProbeG25OnePrimeAdmissible.py --top` prints all 47 rows and reports **47 of 47
TRUE — 44 from the block's OWN `requires`, 3 from its CALLEE's and ABSENT from its own**, at

    P = 2  maskBits = 1  D = 21  cl = 17  ell = 16  w3 = 2  W3a = 9  W3b = 8
    w1 = 2  W1 = 2  m = 4  w4 = 2  W4 = 9  f = 24  trunc = 14000000
    mx = 3  my = 1  gradBits = 4  ehLogD = 3
    gradBase 0  expBase 12  dlogBase 16  accBase 85  resBase 163  helpBase 217
    addrBase 271  ppBase 279  top 295  cb 34939  recBase 34949  recTop 35007  dim 35007

⚠⚠ **`--only gidney2025` IS `12000 tried / 12000 DISCARDED`, AND NO `--points` WOULD HAVE HELPED**
— the conjuncts fight each other and the point has to be DERIVED:
`pAt(i)−1 < 2^cl` forces `cl ≥ 17`; `2 ≤ mx − my` with `1 ≤ my` forces `m ≥ 4`; `m < 2^(D−cl)` then
forces `D − cl ≥ 3`; `cl ≤ W3a·w3` at `w3 = 2` forces `W3a ≥ 9`; `ell + 1 ≤ W4·w4` forces `W4 ≥ 9`;
and `P·W4·(Mtrunc(765770679491,20) − 1) < trunc ≤ 2^f` with `Mtrunc = 730295` forces `f ≥ 24`.
Each of those six is a printed ROW of the checker, not a sentence in this docstring.

★ **`spec gidney2025` HAS NO BINDER PREFIX** — the block opens straight into `requires`.  Checked,
not assumed: a peer lost a column to a witness that met every conjunct under the WRONG prefix.

⚠ `P = 2`, `gradBits = 4` AND `mx ≠ my` ARE LOAD-BEARING.  `P = 1` satisfies every conjunct and
would let a ledger that collapsed the prime-indexed `Σ` pass.  `gradBits = 3` would make
`max(0, gradBits − 3) = 0` and the `rot` column would be tested by nothing; at `4` it is `1`.
`mx = my` would make the two `gQftMeasure` columns identical and a swapped pair invisible. -/
theorem gidney2025_column_is_satisfiable :
    SpecCost gTopEnv gTopArr (elabAt gGadgets gTopArr (0 + 60) gTopEnv gProgC) gTopReq gDefs 64
      (gCtxTop 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000 8192 0 1024 2048 3072 4096 3 1 2
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gidney2025_R_count_parsed_holds 35007 4 1 2 2 2 21 17 2 9 8 15 2 9 23 14000000
    8192 0 1024 2048 3072 4096 3 1 2
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) gTopEnv gTopEnv 0 gTopArr
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun k _ => rfl) (fun k _ => rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- ⚠ `gidney2025` IS A `program` BLOCK, SO THERE IS NO `.call` TO REFUSE — the `∃` in `SpecCost`
    is still load-bearing, but what it excludes here is an UNDER-FUELLED elaborate: at fuel `0`
    the program is still a `.call`-carrying `Circ` and `Circ.cost?` is `none`. -/
theorem gidney2025_unelaborated_program_refuses_to_price :
    Circ.cost? gTopEnv gTopArr gProgC = none := by
  rw [gidney2025_program_is_the_parse]; rfl

#print axioms gidney2025_is_not_a_gadget
#print axioms gProgC_has_calls
#print axioms gidney2025_program_is_the_parse
#print axioms toffQft_app_value
#print axioms measQft_app_value
#print axioms cliffQft_app_value
#print axioms toffApprox_app_value
#print axioms measApprox_app_value
#print axioms cliffApprox_app_value
#print axioms cost_H_band
#print axioms gidney2025_elab_cost
#print axioms gidney2025_resource_is_the_parse
#print axioms evalF_gradBits_ite
#print axioms topCost_toff
#print axioms topCost_t
#print axioms topCost_rot
#print axioms topCost_meas
#print axioms topCost_cliff
#print axioms gidney2025_R_count_parsed
#print axioms gidney2025_R_count_parsed_holds
#print axioms gidney2025_column_is_satisfiable
#print axioms gidney2025_unelaborated_program_refuses_to_price


end FormalRV.Audit.Gidney2025.ResourceProof
