/-
  FormalRV.Examples.Lookup.Spec — **`SPECS.md` §4 (WINDOWED TABLE LOOKUP / QROM) AS A LEAN OBJECT.**

  The prose spec cannot be discharged by a proof.  This file turns each of its five lines into a
  FIELD VALUE of `FormalRV.QParamSpec.GadgetSpec` (`FormalRV/QParamSpec/Norm.lean:119`), so that a missing line
  is a TYPE ERROR and the circuit is carried, not cited.

  ## WHAT IS STATED HERE, AND WHAT IS NOT

  Statements only.  Nothing about the program is proved: every obligation is a `Prop`-valued `def`
  named per `SPEC_NORM.md` §7 (`lookup_W` / `lookup_S` / `lookup_A` / `lookup_R_count` /
  `lookup_R_depth` / `lookup_N`), and `lookupSpec` (§9) is the ASSEMBLER — it takes those as
  hypotheses and returns the `GadgetSpec`.  Compiling it with no `sorry` is exactly the check that
  the statements below have the record's field shapes: a missing, mistyped or mis-quantified line
  would be a type error there.  ★★ **THAT CHECK HAS NOW RUN, 2026-08-15: `lake build Exercise` is
  EXIT=0 and this file contributes 41 `#verify_clean` ACCEPTs (19 when that note was written;
  the count is re-measured, not carried forward).**  The previous note here said the
  opposite — that an in-flight change to `Circ.call`'s arity had `CostSym`, `Lang/Elab`, `Layering`
  and `GateLangLower` red, that `lake build FormalRV.Examples.Lookup.Spec` exited `1` without reaching this
  file, and that every "compiled" / "`#verify_clean`" / "`#guard`" claim below should be read as a
  claim about the last green build.  That lane has landed; the claims below are about today's tree.
  §11 item 4 is closed.

  What IS proved here is small and deliberate: the compiled controls of §8, which keep the resource
  closed form, the fuel choice, the three truncation traps and the two degeneracies honest.

  ## ★★★★★★ THE HEADLINE, AND IT CHANGED ON 2026-08-16 — THE **PROGRAM** WAS WRONG, AND IT IS FIXED

  `SPECS.md` §4's `S` is the COHERENT load: `|k⟩|y⟩ ↦ |k⟩|y ⊕ T[k]⟩` for every address
  SIMULTANEOUSLY, *"linearity is the content, since a classical loader satisfies the per-`k`
  statement"*.  That line is stated below, in full strength, as `lookupS` (§4).  **It has never been
  weakened, and it is not weakened now.**

  ⚠⚠ **THIS SECTION USED TO READ "THE HEADLINE, AND IT IS BAD NEWS — `S` IS FALSE FOR THIS
  PROGRAM".**  That was true of the program that shipped until 2026-08-16, and §10a-bis still proves
  it, in full, about that program under its own name (`lookupProgOLD`).  What changed is the
  program, not the claim.

  ### THE ADJUDICATION: SPEC OR PROGRAM?

  The owner's rule is that a spec FALSE OF A CORRECT PROGRAM is a wrong spec, and a spec
  TRUE-OF-THE-PAPER but false of a DEFECTIVE program means the program is wrong.  This is the
  second case, on three independent grounds:

  1. **A QROM read is COHERENT by definition.**  Unary iteration (Babbush et al.; GE2021 §"lookups")
     exists to load a table into a register whose ADDRESS IS IN SUPERPOSITION; every call site in
     `Gidney2025Paper.lean` and `GE2021Paper.lean` feeds it a superposed address.  A per-address
     spec would be satisfied by a loader that measured the address first — the exact behaviour the
     construction is designed to avoid.  `lookup_S_classical` (§4) is that weaker reading, kept
     unproved and unused so the substitution cannot be made silently.
  2. **The Z-basis release is NOT PAPER-FAITHFUL either.**  The AND-uncompute GE2021 cites is
     Gidney 2018 (arXiv:1709.06648), whose release is an **X-basis** measurement plus a
     classically-controlled `CZ`.  `Circ.mz` is a computational-basis measure-and-reset, which is a
     different gadget, not a different rendering of the same one.  So the old program was not "a
     faithful program failing an over-strong spec"; it was UNFAITHFUL.
  3. **The repo had already adjudicated the same defect class the same way.**  `measAdder`'s release
     was corrected from `Circ.mz` to `measANDNRelease` on 2026-08-14 with owner authorisation, and
     the superseded form survives only as `zBasisReleaseOLD`.  Lookup was the uncorrected instance.

  ### THE REPAIR, AND WHAT IT COST

  `Exercise/programs/Lookup.qprog` — the SOURCE of `FormalRV.QParamSpec.Programs.lookup` — now calls
  `unaryQROMCoh` / `unaryQROMSegCoh` instead of `unaryQROM` / `unaryQROMSeg`.  ⚠ **NO FROZEN FILE
  WAS EDITED.**  Both corrected gadgets already existed in `FormalRV/Shor/Program/GidneyPrograms.lean`
  (shipped 2026-07-30 for exactly this repair), so the change is the gadget name in the `.qprog`
  source plus the two surface ports that mirror it (`FormalRV/QParamSpec/Core/Programs3.lean`,
  `FormalRV/QParamSpec/Core/WireCensus.lean`).  `FormalRV/QParamSpec/ProgramsQ.lean`'s library gate checks the file's
  gadget blocks against the frozen library, so the two cannot drift.

  ⚠ **AND IT WAS NOT FREE — TWO LINES MOVED, exactly as §11 item 1 predicted for the first and did
  not predict for the second.**
  * `cliff`: the release goes from `measure ; cif (X)` (`1` Clifford) to
    `H ; measure ; cif (H ; CX ; H ; X)` (`5` Clifford), so the per-node tally rises `3 → 7` and
    `lookupCost.cliff` is now `7(2^d − 1) + 1 + Σ popcount`.  `t`, `toff`, `meas`, `rot`,
    `toffoliDepth` and `maxLayerWidth ≤ 1` are ALL unchanged — MEASURED at §10b's points, not
    assumed.
  * `lookupFuel`: `6d + 7 → 6d + 10`.  The longer release body pushes the `isGround` threshold out;
    §10b pins the new measured minima (`6, 16, 22, 28` at `d = 0,1,2,3`) from both sides.  ⚠ The old
    docstring's claim that `6d + 7` is `isGround` would have become FALSE and is corrected rather
    than deleted.

  ### WHAT IS NOW PROVED, AND WHAT IS NOT

  ⚠⚠⚠★★★★★★ **2026-08-20 — THE `S` FIELD WAS A REFUTED CLAUSE AND IS NOW A CORRECT, OPEN ONE.
  READ THIS BEFORE THE REST OF THE SECTION.**  `LookupObligations.S_holds`, `lookupSpec.S`,
  `lookup_S`, `LookupStructure.lookupA_pointwise`, `lookup_A_holds_of_S`,
  `lookupSpec_fourSlotsFilled` and `LookupResource.lookupSpec_fiveSlotsFilled` all named `lookupS`,
  which `lookupS_holds_is_refuted_at_demoTbl` PROVES uninhabited at `(1, demoTbl)` — so every
  consequence they carried, including the discharge of `GadgetSpec.A_holds`, was VACUOUS.  All
  seven now name `lookupS_recorded` (§4-bis).  `lookupS` survives ONLY as §4's refuted historical
  statement, with its four refutations.  ⚠ Nothing was proved by this change and nothing was
  weakened by it: the data content of the two readings is identical and the new one is UNPROVED at
  every point.  ⚠ It is not vacuous either — `lookupS_recorded_fails_at_the_old_lowering` (§10a-bis)
  refutes it of the superseded Z-basis release at `d = 1`, an index `lookupW_is_inhabited` admits
  and `lookupW_at_d_zero_is_empty` distinguishes from the `d = 0` degeneracy.

  ⚠⚠⚠ **THIS PARAGRAPH SAID `lookup_S_holds_at_demo : lookupS 1 demoTbl 4 demoEnv demoCom` WAS
  PROVED, AND ON 2026-08-18 THAT BECAME FALSE.**  It is corrected here, not deleted.
  `Circ.toBaseCom` now HONOURS `Circ.measure`'s record index (it used to pattern-match it away), and
  `Circ` keeps record slots and qubit wires in ONE index space.  Two consequences, both fatal to the
  old claim and neither a proof-engineering accident:

  1. The X-basis release leaves its outcome ON A WIRE, so the channel output is a rank-TWO cq state
     while `lookupS` demands a rank-ONE density.  The bridge the proof used,
     `GE2021UnlookupMeasuredRelease.andRelease_c_equiv_measANDUncompute`, was DELETED UPSTREAM FOR
     CAUSE.  `lookupS_recorded` (§4-bis) is the record-sliced reading a recording release can meet.
  2. At the demo layout the record base `cb = 0` ALIASED the address band, so the release recorded
     into and then measured the ADDRESS wire.

  ⚠⚠★★★★★★ **AND REASON 2 IS FIXED, 2026-08-19 — REASON 1 IS NOT, AND THAT IS THE WHOLE POINT.**
  The record base is no longer a free parameter pinned to `0`: a program's slot `c[j]` IS record
  wire `qubits + j`, so `FormalRV/Examples/Lookup/LookupLegacy.prog` passes its own declared qubit width
  `ctrl + 1` and `lookupEnv` lost its `("cb", 0)` binding.  MEASURED: the record band is
  `[ctrl+1, ctrl+2^d)`, disjoint from every qubit band; `LookupW.hdim` was STRENGTHENED to
  `ctrl + 2^d ≤ dim` to keep it inside the register, and `cleanInput` gained a clause putting it in
  `|0⟩`.  Consequences, each compiled:
  * `demoRelease_records_into_a_private_slot` REPLACES `demoRelease_records_into_the_address_band`,
    which is refuted; `LookupW_constrains_the_record_band` REPLACES
    `LookupW_says_nothing_about_the_record_band`, whose three conjuncts are all now false.
  * `LookupStructure.demoRelease_cleans_the_ancilla` REPLACES
    `demoRelease_leaves_the_ancilla_dirty` — the correction now fires on the right branch.
  * ⚠ **AND A PROVED RESULT WAS LOST, NOT UPGRADED**: `LookupStructure.lookup_A_fails_at_demo` is
    WITHDRAWN.  `A` at the demo point is now OPEN, where it was REFUTED.
  * ★ `lookupS_holds_is_refuted_at_demoTbl` SURVIVES, re-proved from reason 1 alone
    (`lookupS_fails_at_the_shipped_lowering`) instead of from the aliasing — a strictly better
    reason, because moving wires cannot close it.

  ⇒ `demoChannel_is_the_coherent_load`, `lookup_S_holds_at_demo` and
  `the_release_is_exactly_what_S_separates` remain WITHDRAWN at §10a-ter-bis, which states each of
  them in full.  `lookup_S_stands_open` is what the file claims now.

  ★ **STILL PROVED, AND UNCHANGED:** the refutation of the SUPERSEDED program (§10a-bis) — one spec,
  one configuration, and a Z-basis release that collapses the address.  (Its width index moved
  `4 → 5` with `hdim`; the CIRCUIT is byte-identical, because `cb` is dead in `unaryQROM`.)

  ⚠ **NOT PROVED:** `lookup_S d tbl` in full (∀ `dim`, ∀ layout, ∀ `W`, ∀ `d`), and therefore
  `LookupObligations` is still NOT inhabited.  The obstruction is structural and is residual (a):
  `Circ.instantiate` cannot unroll `unaryQROMSegCoh` at symbolic `d`, and unrolls the leaf
  `forRange "j" 0 W` only at concrete `W`, so `lookupElab` is not a term a ∀-`d`/∀-`W` induction can
  see.  The shipped route for that is
  `GE2021/QROM/CoherentReader.qromXCoh_channel_parametric` — a ∀-depth, ∀-layout, ∀-superposition
  channel theorem for this very gadget — and connecting it to `elabAt` is the open work.  §11 item 1.

  ⚠ Everything about `d ≥ 2`, about other layouts and about other `dim` is therefore UNPROVED on
  both sides: §10a-bis's refutation is also only at `d = 1` (its own "WHAT IS NOT PROVED" is
  unchanged).

  ## NINE SHARPENINGS OF THE PROSE — every one of them visible, three of them WEAKENINGS

  `SPECS.md` §4 is the STARTING POINT.

  1. **`W`: "table of length EXACTLY `2^w`" is kept, and it is the load-bearing clause.**  The
     language's table is an `ArrEnv` = `List (String × (Nat → Nat))` (`GateLang.lean:34`) — a TOTAL
     function, so it has no intrinsic length and `GExpr.idx` on a missing name returns `0`
     (`:65-68`).  A `List Nat` supplied through `List.getD` is therefore SILENTLY ZERO-PADDED,
     exactly the truncation shape the prose warns about.  `lookupAenv` is written as that padding
     function ON PURPOSE and `LookupW.hlen : tbl.length = 2 ^ d` is what refuses it.
     ★ COMPILED: `short_table_is_indistinguishable` — `[1,2,3]` and `[1,2,3,0]` elaborate to the
     SAME TERM at `d = 2`.  So this is a refusal of something the language really cannot see.
  2. **`W`: a SECOND truncation trap the prose does not mention — the WORD width.**  The leaf emits
     one `CX` per set bit `i < W` of `T[k]`, so bits at or above `W` are DROPPED.  Without
     `LookupW.hword : ∀ k < 2^d, T[k] < 2^W` the `S` line would have to read `y ⊕ (T[k] mod 2^W)`.
     ★ COMPILED: `overwide_word_is_indistinguishable` — `[5,2,3,0]` and `[1,2,3,0]` elaborate to the
     SAME TERM at `W = 2`.  Adding the clause STRENGTHENS `S`.
  3. **`W`: `1 ≤ posStride`.**  The word-bit map is `i ↦ posBase + posStride·i`; at `posStride = 0`
     every word bit XORs onto ONE wire and the load is not a load.  ★ COMPILED:
     `stride_zero_collides` — at `posStride = 0` the wire `posBase + 1` is never touched.
  4. **`W`: `1 ≤ d` and `1 ≤ W`, and BOTH degeneracies are demonstrated, not assumed.**  At `d = 0`
     the elaborate has ZERO Toffoli and ZERO measurement (`d_zero_is_a_real_degeneracy`) — there is
     one address, so "for every address simultaneously" is a claim about a single branch and the
     coherence content is empty.  At `W = 0` the elaborate does not depend on the table at all
     (`W_zero_is_table_blind`).  The repo has four loops that "succeed" vacuously at length 0; these
     two are shown to be real.
  5. **`W`: general disjointness ⇒ an ORDERED LAYOUT.**  ⚠ **WEAKENING.**
     `addrBase + d ≤ ancBase ≤ posBase`, `posBase + posStride·W ≤ ctrl < dim`.  General
     disjointness admits layouts this refuses (interleaved bands; a strided target whose gaps hold
     other data — which is precisely what `unaryQROMSeg`'s SEGMENTED layout exists for).  Taken
     because it is the repo's convention for a band hypothesis (`ExI_Adder`'s
     `hfit : q + (2*n+1) ≤ dim`, `Grover`'s sharpening 1), and because `SPECS.md` §4 omits the `dim`
     bound entirely — without it `S`'s projectors are about wires that do not exist.
  6. **`W`: the INPUT-STATE precondition is stated inside `S`/`A`, not in the `W` field.**
     ⚠ Visible placement change, not a weakening.  The `d` ancillas and the held control wire must
     ARRIVE in `|0⟩` (`cleanInput`); `GadgetSpec.W : Nat → VarEnv → Prop` has no state argument, so
     the clause cannot live there.  It is a hypothesis of every claim it is a precondition of.
  7. **`A`: the prose is INCOMPLETE and its completion is a NON-claim.**  §4 says only *"unary
     iteration ancillas returned to `|0⟩`"*.  The program also borrows the held control wire — and
     `X(ctrl)` is NEVER undone, so `ctrl` ends in `|1⟩`.  `lookupA` states the ancilla clause, the
     `ctrl = |1⟩` clause, AND that `ctrl` is NOT `|0⟩` (the DJ `A3` pattern: a later hand that
     "tidies" `A` into a cleanliness claim must DELETE a field to do it).
  8. **⚠⚠ `R` count: THE PROSE NUMBER IS WRONG FOR THIS PROGRAM.**  §4 says
     *"`2^w − w − 1` Toffoli (G2025's closed form)"*.  The gadget this program actually calls costs
     **`2^d − 1`** Toffoli — the repo's own `toffoli_unaryQROMAt = 2 ^ d - 1`
     (`CainXu2026/L2_ArithmeticFaithful.lean:76`) says the same, and §10b pins it on the elaborate
     at EIGHT points — ⚠ as `#guard`s, on the compiler's evaluator, NOT as §8 theorems; the earlier
     wording here said "§8 … twelve parameter points" and was wrong on both counts (adversarial
     review 2026-08-14).  `2^w − w − 1` belongs to a DIFFERENT construction.  The prose also
     omits the `2^d − 1` MEASUREMENTS entirely — the count that makes sharpening ⚠★ above visible —
     and the Clifford count, which is the only place the TABLE enters the cost.
  9. **`R` depth: `O(2^w)` ⇒ an EXACT claim in the shipped layer model.**  `toffoliDepth = 2^d − 1`
     (equal to the count) AND `maxLayerWidth ≤ 1`: the schedule extracts NO parallelism at all,
     which is the strongest form of "sequential by construction".  Same shape as
     `ExG_NestedShape.nested_R_depth` and `Grover`'s sharpening 5.

  ## ⚠ TWO RESIDUALS THIS LANE INHERITS AND CANNOT CLOSE

  **(a) `GadgetSpec.rknown` MUST CARRY `d`, so the `R` field is not ∀-parametric in the address
  width.**  ⚠ WEAKENING, and it is structural rather than chosen.  `unaryQROMSeg` RECURSES on `d`
  through `Circ.call`, and `Circ.costSymN` is `none` on a `.call` (`CostSym.lean:118`) — there is no
  loop node for the symbolic walk to sum over.  `Circ.pevalAt` can only unfold the recursion if `d`
  is in `known`.  ★ `Norm.lean:168` anticipated exactly this (*"window widths; `§4 Lookup`'s
  recursion guard"*), and the LOOP bound `W` is NOT in `rknown`, so `R` stays symbolic in the word
  width, in the whole layout and in the table.  §8's `rknown_must_carry_d` compiles the necessity.
  ⇒ `lookupSpec` is a FAMILY indexed by `(d, tbl)`; ∀-parametricity in `d` is recovered by
  quantifying over the family, and `lookup_R_count_at_every_d` (§10) states that reading.

  **(b) `GadgetSpec.loopsLive` IS VACUOUS — AND ⚠ THE CAUSE IS UNIVERSAL, NOT LOOKUP-SPECIFIC.**
  This is a THIRD instance of `SPECS.md` (D3).  ⚠ An earlier version of this paragraph blamed
  `loopsRun`'s catch-all arm returning `true` on `.call` (`Norm.lean:107`).  That explains only the
  SOURCE-level conjuncts of `lookup_loopsLive_is_vacuous`.  **The field itself is stated on the
  ELABORATE, and `Circ.instantiate` UNROLLS every `forRange`/`forRangeH`/`forRangeDown` into a
  `seq` chain — or into `.skip` at zero trips (`GateLang.lean:1539-1550`).  A fully-fuelled
  elaborate therefore contains NO loop node at all, and `loopsRun aenv env (elabAt …) = true` for
  EVERY program and EVERY environment.**  `Norm.lean:154` is thus structurally vacuous for all five
  lanes — DJ and Shor included; what keeps THEIR `D3` note honest is their SOURCE-level guard, not
  this field.  §8 compiles both readings at both degenerate points.  The guard that carries the
  load here is `W` (clauses `hd`, `hW`), and the evidence that those clauses are not decoration is
  §8's two degeneracy theorems.
-/
import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
import FormalRV.Shor.Program.Layering
-- ★ 2026-08-18: `Circ.measSlots` — the classical slots a program WRITES, in program order and
-- DELIBERATELY NOT deduplicated.  `Circ.wires` and `Layering.opSupports` merge qubit indices with
-- record slots into ONE index space, so once the lowering honours `Circ.measure`'s record index
-- every index-space claim has to name which of the two spaces it is about.  §10a-ter-bis and §10b.
import FormalRV.Shor.Program.Elaborate
-- `outcomeProb` — the shipped single-wire Born read-off; `N` reads ONE target wire, so no band
-- generalisation is needed here (contrast `FormalRV/QParamSpec/DJ.lean` §3, which had to add one).
-- Its closure also supplies `CircTwoRailBridge.pureOf`.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
-- ★ 2026-08-16: the corrected release.  `measANDUncompute_perfect` was the coherence theorem for
-- Gidney's X-basis measured AND-uncompute, reached through
-- `GE2021UnlookupMeasuredRelease.andRelease_c_equiv_measANDUncompute`.
-- ⚠ 2026-08-18: THAT BRIDGE NO LONGER EXISTS — it was deleted upstream for cause when the lowering
-- began honouring the record index (§10a-ter).  The import is KEPT because `conj_outer_product`
-- (used by `demoStepU`) lives here; `measANDUncompute_perfect` is no longer applicable to the
-- shipped release, and nothing below appeals to it.
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
-- ★ 2026-08-16 (one-rail audit): `RecordedRelease.pureOf_ne_of_bit` is the shipped fact that two
-- basis LABELS disagreeing on a wire have different density matrices.  §10a-bis needs its
-- contrapositive so that every statement there can be phrased on `c_eval` alone — see
-- `pureOf_bit_eq`.  Imported rather than re-proved.
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.RecordedRelease
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Lookup.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open Matrix

/-! ## §1. THE PROGRAM, ITS ENVIRONMENTS, AND ITS FUEL — the `GadgetSpec` data fields -/

/-- ★ **THE CIRCUIT.**  Not a copy: the canonical term of `FormalRV/QParamSpec/Programs.lean:81`. -/
def lookupProg : Circ := FormalRV.QParamSpec.Programs.lookup

/-- ★ Where its `call`s resolve.  Closure: `unaryQROM → unaryQROMSeg` (self-recursive), both in the
Gidney library.  `FormalRV.QParamSpec.Oracles.exerciseGadgets` is prepended for uniformity with the other four
lanes; `GadgetEnv.find` takes the first match and the two share no name, so this is the same
environment `FormalRV.QParamSpec.GadgetLibrary.fullEnv` would give — without running `Emit`'s file-writing `#eval`. -/
def lookupGenv : GadgetEnv :=
  FormalRV.QParamSpec.Oracles.exerciseGadgets ++ FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets

/-- ★ **THE TABLE, AND THE ZERO-PADDING TRAP MADE EXPLICIT.**

`ArrEnv` is `List (String × (Nat → Nat))` — a TOTAL function, with no length.  A `List Nat` reaches
the language only through a padding function, and `List.getD` pads with `0`.  Writing it here rather
than hiding it is the point: `LookupW.hlen` is what makes the padding unreachable, and §8's
`short_table_is_indistinguishable` shows that without it the language cannot tell a short table from
a zero-extended one. -/
def lookupAenv (tbl : List Nat) : ArrEnv := [("T", fun k => tbl.getD k 0)]

/-- The parameter point, as the program's SEVEN names.

⚠⚠⚠★★★★★★ **RESTATED 2026-08-19 — THE ENVIRONMENT LOST ITS EIGHTH BINDING, AND THE REPAIR THIS
DOCSTRING USED TO PRESCRIBE WAS IN THE WRONG DIRECTION.**

It said, correctly, that `"cb" ↦ 0` had stopped being a harmless pin: *"`cb` IS A DEAD PARAMETER …
so it is pinned to `0` rather than quantified"* was true of the ALIASED lowering, which discarded
`Circ.measure`'s record index; `Circ.toBaseCom` honours it now, so `unaryQROMSegCoh`'s
`measure`/`cif` really do name slot `cb + 2^d − 2` and `cb` REACHES THE LOWERED TERM.  It then said
*"Making `cb` an explicit NINTH PARAMETER is the right repair"*.  ⚠ **THAT IS THE OPPOSITE OF THE
CONVENTION THAT LANDED.**  A program's slot `c[j]` IS record wire `qubits + j`, so the record base a
program hands its callee is its OWN declared `q:` width and cannot be a free parameter at all.
`FormalRV/Examples/Lookup/LookupLegacy.prog` now declares `program[q: ctrl + 1, c: 2^d - 1]` and passes the
LITERAL `ctrl+1`; `cb` is bound by INSTANTIATION inside `unaryQROMCoh`, not by this environment.
⇒ the arity went 8 → **7**, not 8 → 9.

⚠⚠ **AND LEAVING `("cb", 0)` HERE WOULD HAVE BEEN SILENT.**  `GExpr.eval`'s var arm is
`((env.find? …).map (·.2)).getD 0` (`GateLang.lean:79`), so an unbound `"cb"` evaluates to `0` and
a stale binding evaluates to `0` — NOTHING errors either way.  The binding is removed because it
names a parameter the program does not have, not because the build would complain.

★ WHAT THE OLD PIN COST, MEASURED, and it is why the convention changed: with `cb := 0` at
`d = 4, ctrl = 12` the record band was `[0 .. 14]` while the qubit footprint was `[0 .. 12]` — the
records SWALLOWED THE ENTIRE QUBIT REGISTER.  At the demo layout it was smaller and just as fatal:
one record slot, at wire `0 = addrBase`.  Under `cb := ctrl + 1` the band is `[ctrl+1, ctrl+2^d)`
and is disjoint from every qubit band (§10b re-measures this at the new base). -/
def lookupEnv (d W addrBase ancBase posBase posStride ctrl : Nat) : VarEnv :=
  [("d", d), ("W", W), ("addrBase", addrBase), ("ancBase", ancBase), ("posBase", posBase),
   ("posStride", posStride), ("ctrl", ctrl)]

/-- Elaboration fuel.  ⚠ **NOT A CONSTANT, AND IT CANNOT BE.**  `unaryQROMSeg` recurses on `d` via
`Circ.call`, and `Circ.instantiate`'s fuel bounds CALL depth — so the fuel is linear in `d` where
DJ's and Grover's are constant.  `6·d + 10` is the threshold at which the elaborate is `isGround`,
and it is TIGHT at every `d ≥ 1` — §10b's measured minima are `16, 22, 28` at `d = 1, 2, 3`.
⚠⚠ **THIS DOCSTRING SAID `6·d + 7`, WHICH IS THE SUPERSEDED PROGRAM'S LAW AND IS FALSE OF THIS
ONE**; the X-basis release is four fuel deeper (§10a-bis).  ★★ AND THE `isGround` CLAIM IS NO LONGER
A `#guard`: `FormalRV/QParamSpec/LookupStructure.lean`'s `lookupElab_isGround` proves it ∀ `d`, ∀ `W`,
∀ layout, ∀ table, by INDUCTION on the `unaryQROMSegCoh` recursion — the kernel never has to reduce
`isGround` on a concrete term.  The law does not depend on `W` or on the layout, and that is now
proved rather than measured.  ⚠ Fuel is the knob that fails SILENTLY (`elab_fuel_zero`); here it cannot,
because too little fuel leaves a `.call` and `Circ.toBaseCom` then returns `none` — a FAILED
`lookup_W`, not a weaker theorem. -/
def lookupFuel (d : Nat) : VarEnv → Nat := fun _ => 6 * d + 10

/-- The elaborate at a parameter point — the ONE object every obligation below is stated about. -/
def lookupElab (tbl : List Nat) (d W addrBase ancBase posBase posStride ctrl : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10)
    (lookupEnv d W addrBase ancBase posBase posStride ctrl) lookupProg

/-- Its lowering into the repo's quantum IR at width `dim`.  `elab → lower`, the canonical path,
no third arrow. -/
noncomputable def lookupLower (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Option (BaseCom dim) :=
  (lookupElab tbl d W addrBase ancBase posBase posStride ctrl).toBaseCom
    (lookupAenv tbl) dim (lookupEnv d W addrBase ancBase posBase posStride ctrl) 0

/-! ## §2. `W` — WELL-FORMEDNESS.  Highest priority: without these the claim is about another
operator (`SPEC_NORM.md` §1).

★★★ **RE-SOURCED 2026-08-20 — EIGHT OF THE NINE CLAUSES ARE NOW THE PARSE OF THE `.prog` FILE.**
`FormalRV/Examples/Lookup/LookupLegacy.prog` grew a `spec program:` block whose `requires` line carries `hd`,
`hW`, `hstride`, `hanc`, `hpos`, `hctrl`, `hdim`, `hword`, and `lookup_requires` below IS its parse
(`spec_def`, the same mechanism, the same file and the same `parseChecked` as `prog_def lookup`).
So the precondition and the circuit it is about cannot come from two different texts.

⚠ **ONE CLAUSE IS NOT IN THE `.prog` FILE AND STAYS AS LEAN-SIDE GLUE** — exactly as
`FormalRV/QParamSpec/Grover.lean` leaves `env = groverEnv …` outside its parse.  It is conjoined to the
parse in `LookupW` below, so nothing downstream is weakened; what changed is only WHERE it is
written.

  * **`hlen : tbl.length = 2 ^ d` — NOT EXPRESSIBLE, BY DESIGN.**  `FormalRV/QParamSpec/QParam/GRAMMAR.md` §4
    declares array parameters TOTAL (*"indexed `T[e]`, total — `T[k]` defined ∀ k"*), and the
    interpreter's `ArrEnv` is `List (String × (Nat → Nat))` with no length at all.  A length
    operator would be a NEW `GExpr` constructor — a machinery change this lane does not own, and
    one `GRAMMAR.md` deliberately excludes.  RULED, not deferred.

★★★ **`hword` MOVED INTO THE `.prog` FILE ON 2026-08-20 — THE ARRAY READ IS NOW HONEST.**  The
line `∀ k < 2^d . T[k] < 2^W` always PARSED (`SProp.allLt`, `GExpr.idx`, and `holdsIn`'s `allLt`
arm is literally `∀ x, x < b.eval … → holdsIn ((v,x) :: env) …`).  What refused it was
`Err.specArrayRead`, thrown on ANY array read in a `requires` because every Phase-1 consumer of
`SProp.holds` passed `ArrEnv := []`, and `GExpr.eval`'s `.idx` arm silently returns `0` for an
absent table.  TWO things changed, together:

  1. `FormalRV/QParamSpec/Parser.lean` now CONDITIONS that refusal on the file's `arrays` line — a read of a
     DECLARED array is admitted, an undeclared name is still refused.  Both directions are
     controls in `FormalRV/QParamSpec/ParserCheck.lean` ((ii), (ii-b), (ii-c)), differing in exactly one
     header line, so the refusal stays attributable to the DECLARATION.
  2. `LookupW` below stops passing `[]` and passes the real supplier `lookupAenv tbl`.

⚠⚠ **THE TWO NAMES MUST AGREE, AND IT IS SILENT IF THEY DO NOT.**  `LookupLegacy.prog` declares
`arrays  T`; `lookupAenv tbl = [("T", fun k => tbl.getD k 0)]`.  Both are the string `"T"`.  Were
they different, `aenv.find?` would return `none`, `.idx` would evaluate to `0`, and the clause
would read `∀ k < 2^d, 0 < 2^W` — true at every table, asserting nothing about it.  VERIFIED by
probe: `lookup_requires.holds` at the real `aenv` is `Iff.rfl`-equal to `… ∧ ∀ k, k < 2^d →
tbl.getD k 0 < 2^W`, which could not hold if the read were the constant `0`. -/

/-! ★★★ **`lookup_requires` — THE PARSED `requires` OF `FormalRV/Examples/Lookup/LookupLegacy.prog`**: eight of
the nine `W` clauses, as DATA.  The `Prop` appears only when `SProp.holds` is applied, in `LookupW`.
⚠ A `spec_def` cannot carry a `/-- … -/` docstring, hence this `/-! … -/`. -/
spec_def lookup_requires from "FormalRV/Examples/Lookup/LookupLegacy.prog" for "program"

/-- ★ **THE PRECONDITIONS**, on the NUMBERS and on the TABLE.  Nine clauses; sharpenings 1–5 of the
header are `hlen`, `hword`, `hstride`, `hd`/`hW` and the four band clauses.

The first conjunct is the PARSE (`hd`, `hW`, `hstride`, `hanc`, `hpos`, `hctrl`, `hdim`, `hword`,
in that order, the last read against `lookupAenv tbl`); the one that follows is the glue clause the
language cannot state (see §2's ⚠ block).
Every field name survives as a theorem in §2b, at the SAME bare-variable type it had as a
`structure` field, so `hw.hdim` still elaborates and no consumer moved. -/
def LookupW (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Prop :=
  lookup_requires.holds dim (lookupEnv d W addrBase ancBase posBase posStride ctrl)
      (lookupAenv tbl)
    ∧ tbl.length = 2 ^ d

/-! ### §2b. ★★★ THE PIN, AND THE NINE FIELD NAMES THE REST OF THE TREE STILL USES

`LookupW_eq` is `Iff.rfl` — a DEFINITIONAL equality, not an equivalence — so the parsed
precondition is not merely equivalent to the one this lane always proved under, it IS it.

⚠ WHY THE ACCESSORS ARE STATED WITH THEIR ARITHMETIC TYPES AND NOT AS `h.1.1`, `h.1.2.1`, …  An
`obtain`/`.1` against `LookupW` takes its hypotheses' STATED types from the whnf of the parse,
which names `GExpr.eval (("dim", dim) :: lookupEnv …) [] …` rather than `d`.  Those are defeq, but
`omega` matches atoms SYNTACTICALLY, so a projection whose result feeds `omega` must go through
`(LookupW_eq …).mp` to recover the bare-variable spelling.  Doing it HERE, once, is what keeps
every downstream `hW.hanc`/`hW.hdim` site — including `FormalRV/QParamSpec/LookupStructure.lean`'s —
untouched.

⚠ ONE CONSTRUCTION SHAPE HAD TO MOVE: `{ hd := …, hW := … }` structure-instance syntax does not
apply to a `def`, so the three sites that used it now call `LookupW.mk`, which takes the same nine
proofs in the same order. -/

/-- ★★★ **THE PIN: THE PARSED PRECONDITION IS THE ONE THIS LANE ALWAYS PROVED UNDER.**  `Iff.rfl`.
    Edit the `.prog` `requires` line and this breaks. -/
theorem LookupW_eq (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) :
    LookupW tbl dim d W addrBase ancBase posBase posStride ctrl ↔
      ((1 ≤ d ∧ 1 ≤ W ∧ 1 ≤ posStride ∧ addrBase + d ≤ ancBase ∧ ancBase + d ≤ posBase
          ∧ posBase + posStride * W ≤ ctrl ∧ ctrl + 2 ^ d ≤ dim
          ∧ ∀ k, k < 2 ^ d → tbl.getD k 0 < 2 ^ W)
        ∧ tbl.length = 2 ^ d) := Iff.rfl

/-- The nine clauses, in the old FIELD order — the `structure`'s constructor, as a theorem. -/
theorem LookupW.mk {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (hd : 1 ≤ d) (hW : 1 ≤ W) (hlen : tbl.length = 2 ^ d)
    (hword : ∀ k, k < 2 ^ d → tbl.getD k 0 < 2 ^ W) (hstride : 1 ≤ posStride)
    (hanc : addrBase + d ≤ ancBase) (hpos : ancBase + d ≤ posBase)
    (hctrl : posBase + posStride * W ≤ ctrl) (hdim : ctrl + 2 ^ d ≤ dim) :
    LookupW tbl dim d W addrBase ancBase posBase posStride ctrl :=
  (LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mpr
    ⟨⟨hd, hW, hstride, hanc, hpos, hctrl, hdim, hword⟩, hlen⟩

/-- `1 ≤ d` — at `d = 0` there is ONE address, no ancilla and no measurement, so the coherent
    claim has no cross-branch content (`d_zero_is_a_real_degeneracy`). -/
theorem LookupW.hd {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : 1 ≤ d :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.1

/-- `1 ≤ W` — at `W = 0` the read writes nothing and the circuit does not depend on the table at
    all (`W_zero_is_table_blind`). -/
theorem LookupW.hW {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : 1 ≤ W :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.1

/-- ★ **THE ARITY REFUSAL.**  A table of length `≠ 2^d` is REFUSED, not zero-padded.
    ⚠ GLUE — see §2: the grammar declares arrays TOTAL and has no length operator. -/
theorem LookupW.hlen {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : tbl.length = 2 ^ d :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).2

/-- ★ **THE WORD-WIDTH REFUSAL.**  Every entry fits the target band; otherwise `S`'s `y ⊕ T[k]`
    would have to read `y ⊕ (T[k] mod 2^W)`.
    ⚠ GLUE — see §2: it parses as `∀ k < 2^d . T[k] < 2^W`, and the parser then refuses the array
    read with `Err.specArrayRead`. -/
theorem LookupW.hword {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) :
    ∀ k, k < 2 ^ d → tbl.getD k 0 < 2 ^ W :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.2.2.2.2

/-- ★ The word-bit map `i ↦ posBase + posStride·i` is injective on `[0, W)`. -/
theorem LookupW.hstride {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : 1 ≤ posStride :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.1

/-- Address band `[addrBase, addrBase + d)` below the ancillas. -/
theorem LookupW.hanc {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) :
    addrBase + d ≤ ancBase :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.1

/-- Ancilla band `[ancBase, ancBase + d)` below the target. -/
theorem LookupW.hpos {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) :
    ancBase + d ≤ posBase :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.2.1

/-- The strided target span below the held control wire. -/
theorem LookupW.hctrl {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) :
    posBase + posStride * W ≤ ctrl :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.2.2.1

/-- ★★★★★★ **…and everything — QUBITS *AND* RECORDS — inside `dim`.**

    ⚠⚠ **STRENGTHENED 2026-08-19.  THIS CLAUSE READ `ctrl < dim`, AND THAT WAS THE GAP
    `LookupW_says_nothing_about_the_record_band` used to assert.**  `Circ` keeps record slots and
    qubit wires in ONE index space, the program's record base is its own qubit width `ctrl + 1`
    (`lookupEnv`), and the release writes `2^d − 1` slots — so the band is `[ctrl+1, ctrl+2^d)`
    and the register must reach `ctrl + 2^d`.  MEASURED at seven layouts, `d = 1..4`: the
    required width is exactly `dim ≥ ctrl + 2^d`, and at each the record band is DISJOINT from
    every qubit band.

    ⚠ **NOTHING ELSE CAN CATCH AN UNDERSIZED `dim`.**  `Circ.toBaseCom`'s `.measure` arm
    (`GateLangLower.lean:108-110`) emits `Com.meas (off + q.eval …) …` with NO comparison against
    `dim`, so a record slot above the width does not make the lowering `none` — it silently names
    an out-of-range wire.  This clause is the only refusal.

    ⚠ It is a STRENGTHENING, and it costs: the whole demo column moved from `dim = 4` to
    `dim = 5` (`3 + 2^1 = 5`), and `lookupNfalse`'s three refused configurations from `dim = 8` to
    `dim = 10` (`6 + 2^2 = 10`), because at the old widths `LookupW` is no longer inhabited and
    every `lookupS`-shaped negative control would have been VACUOUSLY true. -/
theorem LookupW.hdim {tbl : List Nat} {dim d W addrBase ancBase posBase posStride ctrl : Nat}
    (h : LookupW tbl dim d W addrBase ancBase posBase posStride ctrl) : ctrl + 2 ^ d ≤ dim :=
  ((LookupW_eq tbl dim d W addrBase ancBase posBase posStride ctrl).mp h).1.2.2.2.2.2.2.1

/-- `W` in the record's shape, at a FIXED address width `d` and table `tbl` (residual (a)).  Off the
eight-name shape the predicate is `False`, so no obligation below is ever read at an environment the
program was not written for. -/
def lookupW (d : Nat) (tbl : List Nat) (dim : Nat) (env : VarEnv) : Prop :=
  ∃ W addrBase ancBase posBase posStride ctrl : Nat,
    env = lookupEnv d W addrBase ancBase posBase posStride ctrl
      ∧ LookupW tbl dim d W addrBase ancBase posBase posStride ctrl

/-! ## §3. THE CIRCUIT-FREE OBJECT — the ideal coherent load

⚠ `SPEC_NORM.md` rule 2: no spec names a reference CIRCUIT.  Everything below is built from `Nat`
bit operations and the shipped `f_to_vec`; not one line mentions a second circuit. -/

/-- The wire carrying word bit `i` of the loaded word. -/
def posAt (posBase posStride i : Nat) : Nat := posBase + posStride * i

/-- `some i` when wire `w` carries word bit `i`, else `none`.  Well-defined as the load's inverse
only when `posAt` is injective on `[0, W)`, which is `LookupW.hstride`. -/
def wordBitAt (posBase posStride W w : Nat) : Option Nat :=
  (List.range W).find? (fun i => posAt posBase posStride i == w)

/-- XOR the low `W` bits of `x` into the target band, leaving every other wire alone. -/
def xorWord (posBase posStride W x : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun w =>
    match wordBitAt posBase posStride W w with
    | some i => xor (f w) (x.testBit i)
    | none   => f w

/-- Write address `k` into the contiguous band `[addrBase, addrBase + d)`, LITTLE-ENDIAN: wire
`addrBase + i` carries bit `i`.  ⚠ The endianness is not a convention here — it is forced: the
recursion splits on `addrBase + (d−1)` and adds `2^(d−1)` to the covered constant
(`GidneyPrograms.lean:296-303`). -/
def writeAddr (addrBase d k : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun w => if addrBase ≤ w ∧ w < addrBase + d then k.testBit (w - addrBase) else f w

/-- ★ **ONE ADDRESS BRANCH OF THE IDEAL LOAD.**  The address band still reads `k`, the target band
has been XORed with `T[k]`, the ancillas are untouched, and the held control wire is `|1⟩` — which
it is, because `X(ctrl)` is never undone (sharpening 7). -/
def loadAt (tbl : List Nat) (d W addrBase posBase posStride ctrl k : Nat) (f : Nat → Bool) :
    Nat → Bool :=
  setBit (xorWord posBase posStride W (tbl.getD k 0) (writeAddr addrBase d k f)) ctrl true

/-- The density operator of a pure state given by an amplitude vector.  ★ NOT a second rail:
`pureVec_is_pureOf` proves it IS the shipped `CircTwoRailBridge.pureOf` at a basis vector, by
`rfl`.  It is needed because `pureOf` takes a BASIS STATE, and the whole content of `S` is what
happens to a SUPERPOSITION. -/
noncomputable def pureVec (dim : Nat) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) : DensityMat dim :=
  ψ * ψᴴ

/-- The input: an arbitrary superposition over the `2^d` addresses, on an arbitrary basis state of
every other wire.  ⚠ No normalisation hypothesis: both sides of `S` are homogeneous of degree two
in `α`, so the normalised and unnormalised readings are equivalent, and the unnormalised one has no
`∑ |α k|² = 1` side condition for a proof to lean on. -/
noncomputable def inVec (dim d addrBase : Nat) (α : Nat → ℂ) (f : Nat → Bool) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range (2 ^ d), α k • f_to_vec dim (writeAddr addrBase d k f)

/-- The ideal output: the SAME amplitudes on the loaded branches.  `α` is untouched — that is
linearity, and it is the content of the line. -/
noncomputable def outVec (tbl : List Nat) (dim d W addrBase posBase posStride ctrl : Nat)
    (α : Nat → ℂ) (f : Nat → Bool) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range (2 ^ d),
    α k • f_to_vec dim (loadAt tbl d W addrBase posBase posStride ctrl k f)

/-- **THE INPUT-STATE PRECONDITION** (sharpening 6): the `d` unary ancillas, the held control wire
AND the `2^d − 1` record slots arrive in `|0⟩`.  A hypothesis of `S` and `A` because `GadgetSpec.W`
has no state argument.

⚠⚠★★★★★ **THE THIRD CLAUSE IS NEW, 2026-08-19, AND IT IS A WEAKENING OF `S` AND `A` — SAID
PLAINLY.**  Adding a precondition makes `lookupS`/`lookupS_recorded`/`lookupA` ask for LESS, and
none of the three is proved, so this is not "a proof repaired" — it is an obligation narrowed.  The
reason it is nevertheless right, and not a convenience: the X-basis measured AND-uncompute XORs its
outcome INTO the record slot, so a slot that does not start at `|0⟩` carries the wrong outcome and
the `cif` correction fires on the wrong branch.  That is exactly the `hclear` hypothesis of the
shipped `RecordedRelease.ff_mxAtCell_records_and_releases`, whose docstring marks it LOAD-BEARING.
Without it `S` is FALSE rather than open, so the un-narrowed reading was unsatisfiable for a reason
that has nothing to do with the algorithm.

★ The band is `[ctrl+1, ctrl+2^d)` because `lookupEnv` no longer carries a free `cb`: the record
base IS the program's qubit width `ctrl + 1`.  `LookupW.hdim` is what puts that band inside `dim`;
this clause is what puts it in `|0⟩`.  ⚠ The two are independent and BOTH are needed — `hdim`
alone leaves the slots defined but arbitrary. -/
def cleanInput (d ancBase ctrl : Nat) (f : Nat → Bool) : Prop :=
  (∀ i, i < d → f (ancBase + i) = false) ∧ f ctrl = false
    ∧ (∀ j, j < 2 ^ d - 1 → f (ctrl + 1 + j) = false)

/-- The state is supported in the `b`-eigenspace of wire `q`: `P ρ Pᴴ = ρ`.  The `outcomeProb`
shape (`CircBornRail.lean:49`), so `A` and the Born read-off speak the same projector. -/
def SupportedAt (dim q : Nat) (b : Bool) (ρ : DensityMat dim) : Prop :=
  proj q dim b * ρ * (proj q dim b)ᴴ = ρ

/-! ## §4. `S` — THE SEMANTIC ACTION, ON THE CANONICAL PATH.

⚠⚠★★★★★★ **READ §4-bis FIRST.  SINCE 2026-08-20 THE RECORD'S `S` FIELD IS `lookupS_recorded`, NOT
THE `lookupS` OF THIS SECTION.**  `lookupS` is RETAINED, unweakened, as the REFUTED HISTORICAL
STATEMENT — it is the target of four live refutations (`lookupS_fails_at_the_old_lowering`,
`lookupS_fails_at_the_old_lowering_const`, `LookupStructure.lookupS_fails_at_the_shipped_lowering`,
`LookupStructure.lookupS_holds_is_refuted_at_demoTbl`) and deleting it would delete the record of
what was wrong.  It is NOT a field of `lookupSpec`, NOT a hypothesis of any slot-pin, and NOT an
alternative `S`.  ⚠ Anyone who re-points a field at it is re-opening a proved defect. -/

/-- ⚠⚠★★★★★★ **`S` AS IT WAS STATED UNTIL 2026-08-20 — THE COHERENT LOAD, RANK-ONE, AND REFUTED.**
For every amplitude vector `α` over the `2^d` addresses
and every clean surrounding basis state `f`:

    c_eval C ( |ψ⟩⟨ψ| )  =  |φ⟩⟨φ|,    |ψ⟩ = Σ_k α_k |k, y⟩,  |φ⟩ = Σ_k α_k |k, y ⊕ T[k]⟩

∀ `dim`, ∀ the whole layout, ∀ `α`, ∀ `f` — and, through the record's `(d, tbl)` index, ∀ address
width and ∀ table.

★ **WHY THIS SHAPE AND NOT A PER-`k` ONE.**  Taking `α` supported at a single `k` gives exactly the
prose's per-address statement, which a CLASSICAL loader also satisfies; the content is the
off-diagonal terms, and they appear here because the equation is between two RANK-ONE operators.
A channel that maps this family of pure states to those pure states IS the load unitary — the
statement pins amplitudes, not just probabilities, so a phase-dependent loader does not satisfy it
either.

⚠⚠⚠★★★★★★ **AND SINCE 2026-08-18 IT IS UNSATISFIABLE BY THE SHIPPED PROGRAM — READ `lookupS_recorded`
BELOW BEFORE USING THIS LINE.**  This docstring said *"AND IT IS TRUE OF THE SHIPPED PROGRAM AT THE
DEMO POINT (`lookup_S_holds_at_demo`, §10a-ter)"*; that theorem is WITHDRAWN (§10a-ter-bis) and the
sentence was FALSE, so it is corrected here rather than deleted.  `Circ.toBaseCom` now honours
`Circ.measure`'s RECORD INDEX, and `Circ` keeps record slots and qubit wires in ONE index space, so
Gidney's X-basis release leaves its outcome ON A WIRE OF THE SAME REGISTER: the output is a rank-TWO
cq state, two half-weight branches carrying the SAME data label and differing exactly on the record
wire.  The equation above asks for a RANK-ONE density whose record wire reads `f`.  ⇒ No recording
release satisfies it, and that is a fact about the SPEC, not a defect of the program — the receipt
is what Gidney's measured uncompute is for.

⚠ The line is KEPT, unweakened, for two reasons: it is what §10a-bis REFUTES of the superseded
program (a Z-basis release fails it for a completely different reason — it collapses the ADDRESS),
and it is the `dim`-marginal statement any record-sliced reading must reduce to once the record band
is traced out.  ⇒ `lookupS_recorded` is the reading a correct recording program can satisfy, and it
is a `def` next to this one so the substitution cannot be made silently.

⚠⚠⚠★★★★★★ **2026-08-20 — THE SUBSTITUTION HAS NOW BEEN MADE, DELIBERATELY AND LOUDLY.**  Keeping a
REFUTED clause in the record was not honesty, it was vacuity: `LookupObligations.S_holds`,
`lookupSpec.S`, `lookup_S`, `lookupA_pointwise`, `lookup_A_holds_of_S`,
`lookupSpec_fourSlotsFilled` and `lookupSpec_fiveSlotsFilled` ALL took a hypothesis
`lookupS_holds_is_refuted_at_demoTbl` proves uninhabited, so every consequence drawn from them was
true for free.  All seven now carry `lookupS_recorded`.  This `def` keeps its four refutations and
nothing else. -/
def lookupS (d : Nat) (tbl : List Nat) : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C =>
    ∀ W addrBase ancBase posBase posStride ctrl : Nat,
      env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
      LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
      ∀ (α : Nat → ℂ) (f : Nat → Bool), cleanInput d ancBase ctrl f →
        c_eval C (pureVec dim (inVec dim d addrBase α f))
          = pureVec dim (outVec tbl dim d W addrBase posBase posStride ctrl α f)

/-! ### §4-bis. ⚠★★★★★★ `S`, RECORD-SLICED — the reading a RECORDING release can satisfy

New on 2026-08-18, and it exists because `lookupS` above became unsatisfiable, not because it was
inconvenient.  The X-basis measured AND-uncompute performs `2^d − 1` measurements (one per node of
the unary-iteration tree — MEASURED: `Circ.measSlots` of the elaborate is
`[ctrl+1, ctrl+2, …, ctrl+2^d−1]` at `d = 1, 2, 3` and, at the old base, at `d = 4` too; §10b), and each one leaves its outcome on a wire of the SAME register.  So the
output is not `pureVec (outVec …)`; it is the SUM over the `2^(2^d−1)` record patterns of the
coherent load carrying that pattern, each at weight `2^{−(2^d−1)}`.

★ THE DATA CONTENT IS UNCHANGED AND UNWEAKENED.  Every summand is a RANK-ONE `pureVec (outVec …)`
with the same `α` — amplitudes, phases and cross-address coherences intact — and the summands differ
ONLY on the record band.  That is precisely `RecordedRelease` §4's shape (*"the DATA label `g` is
literally the SAME term in both summands — the two branches agree everywhere except the record
wire, so there is no data decoherence"*) summed over the band instead of over one wire.  A
DECOHERENT loader still fails it: `oldChannel_is_the_mixture`'s output has two summands differing on
the ADDRESS and TARGET wires, which no record pattern can produce.

⚠ **THE UNIFORM WEIGHT IS PART OF WHAT MUST BE PROVED, NOT SOMETHING THIS FILE HAS MEASURED.**  At
`d = 1` there is exactly one measurement and `RecordedRelease.h_branch_density` gives each branch
weight `½` outright.  At `d ≥ 2` the `2^d − 1` X-basis measurements sit on different tree nodes and
the claim that every record pattern carries `2^{−(2^d−1)}` is the natural reading, stated here so a
later proof has to hit it — it is NOT evidence and no `#guard` below checks it.

⚠⚠⚠★★★★★★ **THIS BLOCK USED TO SAY THE TWO MISSING WELL-FORMEDNESS CLAUSES WERE OWED, AND IT
CARRIED A DEFECT IN THE STATEMENT ITSELF.  BOTH ARE FIXED, 2026-08-19.**

It read: *"The record band is written at `cb`, and `lookupEnv` pins `cb := 0`; `LookupW` constrains
nothing about it.  At the shipped demo layout the band overlaps the ADDRESS band and this statement
is false there too.  ⇒ It becomes provable only together with the two missing well-formedness
clauses …: the record band must be disjoint from the qubit bands, and `cleanInput` must put it in
`|0⟩` … Those clauses are NOT added here because `lookupW`/`cleanInput` are read by
`FormalRV/QParamSpec/LookupStructure.lean` as well."*  Both clauses are now IN: disjointness is
STRUCTURAL (the record base IS the program's qubit width `ctrl + 1`, so no layout can overlap) plus
`LookupW.hdim`'s `ctrl + 2^d ≤ dim`; cleanliness is `cleanInput`'s third clause.

⚠⚠ **AND THE DEFECT WAS IN THE `writeAddr` ARGUMENT, WHICH THE OLD PROSE DID NOT NOTICE.**  The
record-pattern write below read `writeAddr 0 (2^d − 1) r f` — it placed the pattern at wire `0`,
which was correct ONLY because `cb` happened to be pinned to `0`, i.e. it hard-coded the very
aliasing the surrounding paragraph was complaining about.  It is now
`writeAddr (ctrl + 1) (2^d − 1) r f`.  ⇒ this `def` used to be false at every layout with
`addrBase = 0` for a reason unrelated to the program; it is now stated at the band the release
actually writes (MEASURED `[ctrl+1, ctrl+2^d)`, §10b).  ⚠ It is still UNPROVED and no `#guard`
below checks the uniform weight.

★★★★★★ **AND SINCE 2026-08-20 THIS `def` IS THE RECORD'S `S` FIELD** — `lookupSpec.S`,
`LookupObligations.S_holds`, `lookup_S`, and the `hS` hypothesis of every slot-pin.  ⚠ Read what
that does and does not buy: the obligation is now CORRECT AND OPEN where it was FALSE, which is a
strict improvement (nothing under a false clause has content), but it is not a proof of anything.
⚠ It is NOT vacuous at `d ≥ 1`, and the evidence is a NEGATIVE CONTROL, not an argument:
`lookupS_recorded_fails_at_the_old_lowering` (§10a-bis) proves this very statement FALSE of the
superseded Z-basis release at `(d, tbl) = (1, demoTbl)` — a point where `lookupW` is INHABITED
(`lookupW_is_inhabited`), unlike `d = 0` where it is empty (`lookupW_at_d_zero_is_empty`).  A
statement a real program refutes at an inhabited point is not satisfied for free. -/
def lookupS_recorded (d : Nat) (tbl : List Nat) : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C =>
    ∀ W addrBase ancBase posBase posStride ctrl : Nat,
      env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
      LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
      ∀ (α : Nat → ℂ) (f : Nat → Bool), cleanInput d ancBase ctrl f →
        c_eval C (pureVec dim (inVec dim d addrBase α f))
          = ∑ r ∈ Finset.range (2 ^ (2 ^ d - 1)),
              ((1 : ℂ) / 2 ^ (2 ^ d - 1)) •
                pureVec dim (outVec tbl dim d W addrBase posBase posStride ctrl α
                  (writeAddr (ctrl + 1) (2 ^ d - 1) r f))

/-- ⚠ **THE STRICTLY WEAKER PER-ADDRESS READING, STATED SO THAT IT CANNOT BE SUBSTITUTED SILENTLY.**

This is what a basis-state proof delivers, and what a classical loader satisfies.  It follows from
`lookupS` by taking `α` the indicator of `k`.  It is NOT a field of the record and NOT an
alternative `S`; it is here so that a later hand proving it cannot present it as §4. -/
def lookup_S_classical (d : Nat) (tbl : List Nat) : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C =>
    ∀ W addrBase ancBase posBase posStride ctrl : Nat,
      env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
      LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
      ∀ (k : Nat), k < 2 ^ d → ∀ f : Nat → Bool, cleanInput d ancBase ctrl f →
        c_eval C (pureOf dim (writeAddr addrBase d k f))
          = pureOf dim (loadAt tbl d W addrBase posBase posStride ctrl k f)

/-! ## §5. `A` — ANCILLA CLEANLINESS.  Its own line, never folded into `S` (`SPEC_NORM.md` §3).

⚠★ THE IRONY WAS THE LESSON, AND IT IS WORTH KEEPING NOW THAT IT NO LONGER BITES.  While the
release was `Circ.mz`, `A` was expected TRUE precisely BECAUSE of the measurement that made `S`
FALSE: a Z-basis reset forces the ancilla to `|0⟩` deterministically.  A gadget can be perfectly
clean and still destroy the interference its caller depends on — which is why `A` is never allowed
to stand in for `S`.  The corrected X-basis release is clean AND coherent
(`demoLab5_released_is_the_load` gives both at once), so on the shipped program `A` is once again a
consequence of `S` rather than an independent guarantee.

⚠ BUT THE CONVERSE DOES NOT HOLD HERE, AND THE NORM'S WORDING WOULD MISLEAD.  `S` DOES stand in for
`A` on this gadget: `lookupS` logically implies all three `A` clauses (see `lookupA`'s docstring for
the band argument).  `A` is a separate line because of PLACEMENT — no value proof would detect its
failure IN GENERAL — not because it is independent of the `S` actually written here.  Its content is
real only because `S` is not yet proved in general. -/

/-- ★ **`A` — THREE CLAUSES, AND THE THIRD IS THE HONESTY.**

* `A1` — every unary-iteration ancilla `ancBase + i`, `i < d`, is returned to `|0⟩`, for EVERY input
  of the `S` family (not merely from the all-zero state).
* `A2` — the borrowed control wire ends in `|1⟩`.
* `A3` — ⚠ **AND IT IS NOT `|0⟩`.**  `X(ctrl)` is never undone, so the caller gets the wire back
  DIRTY.  `SPECS.md` §4's `A` line does not mention this wire at all; `A3` is what makes the
  omission refutable rather than rhetorical.  Its hypothesis `∃ k < 2^d, α k ≠ 0` is not decoration:
  at `α = 0` the state is the zero matrix and every support claim holds trivially.
  ⚠ **AND `A3` IS NOT AN INDEPENDENT GUARD** — the same honesty `FormalRV/QParamSpec/DJ.lean` records
  about its own `A3`.  Given `A2` and a non-zero state, `A3` follows (a state cannot be supported in
  both eigenspaces of one wire).  It is kept for its documentary role — deleting it is what a
  "tidying" hand would have to do — and must not be counted as a third independent clause.

Support-in-the-eigenspace rather than a partial trace: a state supported in the range of a rank-one
`P` on one wire IS that wire's pure state tensored with the rest.

⚠★★ **THE `∃ C` CONJUNCT IS NOT DECORATION — IT WAS ADDED 2026-08-14 BY ADVERSARIAL REVIEW.**
Without it this field is `∀ C, lowering = some C → …`, which is TRUE THE MOMENT THE LOWERING IS
`none` — `LoweringCert` D1 (`none = none`) re-opened on the `A` line.  Inside the RECORD that hole
is plugged from outside, by `GadgetSpec.lowers`; but `lookup_A` (§10a) is the object
`SPEC_NORM.md` §7 names, and it is stated STANDALONE, so it has to carry its own witness the way
`lookup_W` carries its own.  A guard that only works when read next to another field is not a
guard.

⚠ **AND `A` IS NOT LOGICALLY INDEPENDENT OF `S` — THE HEADER'S "NEVER FOLDED INTO `S`" IS ABOUT
PLACEMENT, NOT ABOUT CONTENT.**  Given `LookupW` (`hanc`, `hpos`, `hctrl`) and `cleanInput`, the
ideal output `loadAt tbl d W addrBase posBase posStride ctrl k f` is `false` at every `ancBase + i`
(`i < d`) and `true` at `ctrl`, FOR EVERY `k` — `writeAddr` touches only `[addrBase, addrBase+d)`,
`xorWord` only the strided target band, and `setBit` only `ctrl`, and the layout clauses put those
three bands strictly below `ancBase`, above `ancBase+d` and at `ctrl` respectively.  So `lookupS`
IMPLIES `A1`, `A2` and (with a non-zero state) `A3`: a discharge of `S_holds` would give `A_holds`
for free.  `A` earns its own line here only because `S` is FALSE for this program — which is the
strongest possible argument for the norm's rule, and the honest way to record it.  Do NOT read the
three clauses as three independent guarantees. -/
def lookupA (d : Nat) (tbl : List Nat) (dim : Nat) (env : VarEnv) : Prop :=
  ∀ W addrBase ancBase posBase posStride ctrl : Nat,
    env = lookupEnv d W addrBase ancBase posBase posStride ctrl →
    LookupW tbl dim d W addrBase ancBase posBase posStride ctrl →
    (∃ C : BaseCom dim,
        lookupLower tbl dim d W addrBase ancBase posBase posStride ctrl = some C)
    ∧ (∀ C : BaseCom dim,
        lookupLower tbl dim d W addrBase ancBase posBase posStride ctrl = some C →
        ∀ (α : Nat → ℂ) (f : Nat → Bool), cleanInput d ancBase ctrl f →
          (∀ i, i < d →
              SupportedAt dim (ancBase + i) false
                (c_eval C (pureVec dim (inVec dim d addrBase α f))))
          ∧ SupportedAt dim ctrl true (c_eval C (pureVec dim (inVec dim d addrBase α f)))
          ∧ ((∃ k, k < 2 ^ d ∧ α k ≠ 0) →
              ¬ SupportedAt dim ctrl false (c_eval C (pureVec dim (inVec dim d addrBase α f)))))

/-! ## §6. `R` — RESOURCE.  An INDEPENDENT path: nothing in this section mentions `BaseCom`,
`c_eval` or a matrix, and nothing in §3–§5 mentions `Cost`.  They share `lookupProg` and nothing
else.

⚠ AND `R` DOES NOT GO THROUGH `elabAt`.  The entry point is `Circ.pevalAt`, which inlines the
`call` and leaves loops symbolic (`GateLang.lean:782`); `Circ.instantiate` would unroll the leaf
loop and turn the claim into a measurement at one `W`.

⚠⚠ **AND THAT SENTENCE IS TRUE OF `lookupRcount` ONLY — `lookupRdepth` DOES GO THROUGH `elabAt`.**
Found by adversarial review 2026-08-14; the paragraph above used to claim it of the whole section
and was FALSE of half of it.  See `lookupRdepth`'s own docstring for the reason (the shipped layer
model has no symbolic form) and §11 item 6 for the residual.  It is recorded, not hidden. -/

/-- Compile-time-known parameters for costing.  ⚠ **`d` IS HERE AND `W` IS NOT**, and that split is
the whole design: `d` is the RECURSION guard (`Norm.lean:168` names this case), `W` is the LOOP
bound.  `rknown_must_carry_d` (§8) compiles the necessity of the first half; the second half is
visible in `lookupRcount`, which quantifies over `W`. -/
def lookupRknown (d : Nat) : VarEnv := [("d", d)]

/-- Call-inlining fuel for `pevalAt`.  Unrelated to `lookupFuel`: that one elaborates, this one does
not.  Same linear law, same reason (the recursion is a `call`). -/
def lookupRfuel (d : Nat) : Nat := 6 * d + 10

/-- Set bits of `x` BELOW `W` — the leaf's own `CX` count for one table row. -/
def wordPop (W x : Nat) : Nat := ((List.range W).filter (fun i => x.testBit i)).length

/-- The table's total set-bit count inside the word window — the ONLY place the cost depends on the
data, and the reason `R` is not table-blind. -/
def tablePop (d W : Nat) (tbl : List Nat) : Nat :=
  ((List.range (2 ^ d)).map (fun k => wordPop W (tbl.getD k 0))).foldl (· + ·) 0

/-- ★ **THE CLOSED FORM**, in the repo's shipped `Cost` vector, and it is NOT the prose's number
(sharpening 8).

The unary tree has `2^d − 1` internal nodes and `2^d` leaves.  Each internal node is one `CCX`
(`{t := 7, toff := 1}`), two `CX` and one measure-and-reset (`measure` + `cif (X)`), i.e. `3`
Clifford and `1` measurement.  Plus the program's own `X(ctrl)`.  Each leaf emits one `CX` per set
bit of its row inside the window.

⚠ The `2^d − 1` factors are ℕ-truncated ON PURPOSE: at `d = 0` the same expression gives `0`
Toffoli and `0` measurements, which is exactly the degeneracy `LookupW.hd` excludes — so ONE
expression covers every `d`.  Pinned in §10b by `#guard` at EIGHT points on `Circ.cost?` of the
elaborate and FOUR more on the symbolic rail — evaluator-checked, not kernel-checked.  (The
earlier text said "twelve points in §8"; §8 contains exactly two cost facts,
`d_zero_is_a_real_degeneracy` and `W_zero_is_table_blind`.) -/
def lookupCost (d W : Nat) (tbl : List Nat) : Cost :=
  { t     := 7 * (2 ^ d - 1)
  , toff  := 2 ^ d - 1
  , cliff := 7 * (2 ^ d - 1) + 1 + tablePop d W tbl
  , rot   := 0
  , meas  := 2 ^ d - 1 }

/-- `R_count` in the record's shape: the predicate the symbolic cost expression must satisfy.

★ ∀-parametric in the WORD WIDTH — one `CostExpr` covering every `W`, not a measurement at one
size.  ⚠ The ∀ over the LAYOUT is a much weaker thing than it looks: `Circ.costN?`/`costSymN` never
read a wire index, so no correct `ce` can fail it.  What it actually buys is a REFUSAL — a `ce`
that read `posBase` or `ctrl` could not satisfy it.  Stated as an achievement in an earlier draft;
corrected 2026-08-14.  ⚠ NOT in `d`: the environment is `lookupEnv d …`, which binds `"d"` to
the record's own `d`.  That is not cosmetic — the `CostExpr` produced by `pevalAt` still contains
free occurrences of `d` inside the table indices, so evaluating it at an environment binding a
DIFFERENT `d` gives a different and wrong number (`rknown_must_carry_d`, second conjunct).  Residual
(a); `lookup_R_count_at_every_d` (§10) is the ∀-`d` reading — ★ and it is a THEOREM since
2026-08-20 (`FormalRV/QParamSpec/LookupResource.lean`), so residual (a) is closed for the COUNT half.
⚠ It is NOT closed for `lookupRdepth`, which is a different obstruction (§11 item 6). -/
def lookupRcount (d : Nat) (tbl : List Nat) (ce : CostExpr) : Prop :=
  ∀ W addrBase ancBase posBase posStride ctrl : Nat,
    ce.eval (lookupEnv d W addrBase ancBase posBase posStride ctrl) (lookupAenv tbl)
      = lookupCost d W tbl

/-- ★ **`R` DEPTH IS A PARALLELISM CLAIM**, and here the claim is that there is NONE (sharpening 9):
the Toffoli depth EQUALS the Toffoli count and no layer ever holds two gates, because every `CCX` of
the unary tree is controlled by the ancilla its parent just wrote, and the ancilla at level `j` is
SHARED by every subtree at that level.  Model: `Layering.toffoliDepth` / `maxLayerWidth` (Cliffords
propagate ready-times but occupy no layer) — the same pair as `ExG_NestedShape.nested_R_depth`.

⚠⚠ **THIS FIELD GOES THROUGH `elabAt`, AND §6's HEADER USED TO DENY IT.**  `lookupElab` IS
`elabAt`, i.e. `Circ.instantiate`, which UNROLLS the leaf `forRange "j" 0 W` at each concrete `W`
(`GateLang.lean:1539-1543`).  So the depth line is a ∀-quantified FAMILY OF MEASUREMENTS on
instantiated circuits, not a symbolic walk — exactly what `SPEC_NORM.md`'s `R` rule and
`Norm.lean:38` forbid, and the opposite of what `lookupRcount` does.  It is a WEAKENING, and it is
structural rather than chosen: `Layering.opSupports` has NO symbolic form — it returns `none` on a
`.call` and evaluates every loop bound with `hi.eval env aenv`, so there is no shipped object
between `pevalAt` and a ground circuit for it to consume.  Repointing it at
`Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d) lookupProg` is the
obvious repair and is UNVERIFIED — do not take it without a build.  §11 item 6.

★★★ **THE `d = 0` CONTENT-FREENESS IS REPAIRED, 2026-08-15 — THE NON-VACUITY CLAUSE IS NOW PART OF
THE OBLIGATION.**  This paragraph used to end "so `lookup_R_depth 0 tbl` is a true statement with no
content.  §11 item 7."  The defect was real and is worth restating, because it is the reason for the
first conjunct below:

`Layering.supportsOf` is `(opSupports …).getD []`, so a FAILED walk yields `layerWidths = []`, hence
`toffoliDepth = 0` and `maxLayerWidth = 0` — which is EXACTLY the pair this claims at `d = 0`
(`2^0 − 1 = 0`).  A successful walk and a failed one were indistinguishable there.  At `d ≥ 1` the
equality conjunct forces the walk to have succeeded; at `d = 0` nothing did, and `lookupRdepth`
carries no `LookupW` hypothesis to exclude it.

⇒ **`(opSupports … ).isSome = true` is now a conjunct**, exactly as in Grover's `groverRdepth`
(`Grover.lean:355`) and MeasAdder's `measAdder_R_depth` — ONE spelling of the non-vacuity guard
across three exercises, which is the point.  ⚠ This STRENGTHENS the obligation: `R_depth_holds` now
owes more than it did.  That is the permitted direction (`SPEC_NORM.md` rule 8 forbids weakening, not
strengthening) and it is the only direction that closes the hole.

★ MEASURED, so this is not a guess: the walk SUCCEEDS on the real elaborate at
`(d,W) ∈ {(1,1),(1,2),(2,1),(2,2),(3,2),(0,2)}` — including `d = 0` — and is REFUSED on the
unelaborated `lookupProg`.  So the clause is satisfiable AND not free (§10b). -/
def lookupRdepth (d : Nat) (tbl : List Nat) : Prop :=
  ∀ W addrBase ancBase posBase posStride ctrl : Nat,
    (opSupports (lookupEnv d W addrBase ancBase posBase posStride ctrl) (lookupAenv tbl) 0 [] []
        (lookupElab tbl d W addrBase ancBase posBase posStride ctrl)).isSome = true
      ∧ toffoliDepth (lookupEnv d W addrBase ancBase posBase posStride ctrl) (lookupAenv tbl)
          (lookupElab tbl d W addrBase ancBase posBase posStride ctrl) = 2 ^ d - 1
      ∧ maxLayerWidth (lookupEnv d W addrBase ancBase posBase posStride ctrl) (lookupAenv tbl)
          (lookupElab tbl d W addrBase ancBase posBase posStride ctrl) ≤ 1

/-! ## §7. `N` — NON-VACUITY.  Guards everything above. -/

/-- The demo table: `d = 1`, `W = 1`, `T[0] = 0`, `T[1] = 1`.  The smallest table on which the read
is address-DEPENDENT — the two rows differ, so a loader that ignored the address cannot pass. -/
def demoTbl : List Nat := [0, 1]

/-- The demo layout at `dim = 5`: address `0`, ancilla `1`, target `2`, held control `3`, and the
RECORD slot `4 = ctrl + 1`.  ⚠ It was `dim = 4` until 2026-08-19, when `LookupW.hdim` became
`ctrl + 2^d ≤ dim`; the fifth wire is the record, not a qubit, and `Circ` keeps both in one index
space. -/
def demoEnv : VarEnv := lookupEnv 1 1 0 1 2 1 3

/-- The demo input at address `k`: everything `|0⟩` except the address band. -/
def demoIn (k : Nat) : Nat → Bool := writeAddr 0 1 k (fun _ => false)

/-- ★ **A STATE THE GADGET MOVES** — and it is an `∃`, so it asserts the lowering EXISTS, and it
names TWO inputs, so it cannot be discharged by a claim about a single point.

At address `0` the target reads `0` (row `T[0] = 0`); at address `1` it reads `1` (row `T[1] = 1`).
That is movement AND address dependence in one statement, on the shipped Born read-off. -/
def lookupNmoves : Prop :=
  ∃ C : BaseCom 5,
    lookupLower demoTbl 5 1 1 0 1 2 1 3 = some C
      ∧ outcomeProb 5 (c_eval C (pureOf 5 (demoIn 0))) 2 true = 0
      ∧ outcomeProb 5 (c_eval C (pureOf 5 (demoIn 1))) 2 true = 1

/-- ★ **FIVE NAMED CONFIGURATIONS WHERE THE SPEC WOULD BE CONTENT-FREE**, as a DISJUNCTION — so
`N_refuted` must refute all five, not merely the easiest.

1. **THE CALLS MUST BE RESOLVED.**  `comReady` of the UNELABORATED program says `Circ.toBaseCom`
   would accept it.  It is false — `lookupProg` is a `.call` tree — which is what makes
   `lookupFuel` load-bearing rather than decorative.
2. **★ THE ARITY TRAP.**  `W` accepting the three-row table `[1,2,3]` at `d = 2`.  It must not:
   `short_table_is_indistinguishable` shows the language CANNOT tell that table from `[1,2,3,0]`,
   so if `W` admitted it the spec would be provable of the wrong circuit.
3. **THE STRIDE TRAP.**  `W` accepting `posStride = 0`, where every word bit XORs onto one wire.
4. **THE WORD TRAP.**  `W` accepting the over-wide row `5` at `W = 2`, whose bit 2 is dropped.
5. **THE COUNT MUST SEE THE TABLE.**  `lookupCost 1 1 [1,1] = lookupCost 1 1 [0,0]` says the
   resource line is table-blind.  It is false — the two differ by two Cliffords — which is what
   stops `R` from being a claim about the tree alone.

★ ATTRIBUTABLE: 2, 3 and 4 use ONE configuration each, differing from an admissible one in exactly
the clause named (`lookupW_refusals_are_attributable`). -/
def lookupNfalse : Prop :=
  lookupProg.comReady = true
    ∨ LookupW [1, 2, 3] 10 2 2 0 2 4 1 6
    ∨ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 0 6
    ∨ LookupW [5, 2, 3, 0] 10 2 2 0 2 4 1 6
    ∨ lookupCost 1 1 [1, 1] = lookupCost 1 1 [0, 0]

/-! ## §8. THE COMPILED CONTROLS — the only proofs in this file.

Every one is a fact the statements above depend on, compiled so that the resource closed form, the
fuel law, the three truncation traps, the two degeneracies and the two residuals cannot drift into
prose.

⚠ The two censuses below are `Nat`-valued SYNTACTIC walks used ONLY by the `#guard`s and by
`lookup_release_measures_the_address`.  They appear in no obligation, define no semantics and no
cost model, and evaluate index expressions with EMPTY environments — sound because they are only
ever applied to a GROUND elaborate (`lookup_fuel_threshold`). -/

/-- Which wires does a ground program MEASURE (computational basis)? -/
def measuredWires : Circ → List Nat
  | .measure q _ => [q.eval [] []]
  | .seq a b     => measuredWires a ++ measuredWires b
  | .ite _ a b   => measuredWires a ++ measuredWires b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => measuredWires b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measuredWires b
  | _            => []

/-- The control PAIR of every `CCX` whose target is wire `w`, in a ground program. -/
def ccxControlsOn (w : Nat) : Circ → List (Nat × Nat)
  | .CCX a b c   => if c.eval [] [] == w then [(a.eval [] [], b.eval [] [])] else []
  | .seq a b     => ccxControlsOn w a ++ ccxControlsOn w b
  | .ite _ a b   => ccxControlsOn w a ++ ccxControlsOn w b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => ccxControlsOn w b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => ccxControlsOn w b
  | _            => []

/-- **PROVED — `pureVec` IS THE SHIPPED `pureOf`, NOT A SECOND RAIL.**  By `rfl`. -/
theorem pureVec_is_pureOf (dim : Nat) (f : Nat → Bool) :
    pureVec dim (f_to_vec dim f) = pureOf dim f := rfl

/-- **PROVED — THE UNELABORATED PROGRAM IS NOT `comReady`** (disjunct 1 of `lookupNfalse`). -/
theorem lookupProg_is_not_comReady : lookupProg.comReady = false := by rfl

/-- ★ **PROVED — `W` IS SATISFIABLE, AND AT THE POINT `N` USES.**  `LoweringCert`'s lesson: a
precondition nothing can meet blocks every defect by blocking everything.  This is exactly
`lookupNmoves`'s configuration. -/
theorem lookupW_is_inhabited :
    LookupW demoTbl 5 1 1 0 1 2 1 3 ∧ lookupW 1 demoTbl 5 demoEnv :=
  have h : LookupW demoTbl 5 1 1 0 1 2 1 3 :=
    LookupW.mk (by omega) (by omega) (by norm_num [demoTbl])
      (by intro k hk; interval_cases k <;> norm_num [demoTbl])
      (by omega) (by omega) (by omega) (by omega) (by norm_num)
  ⟨h, ⟨1, 0, 1, 2, 1, 3, rfl, h⟩⟩

/-- ★★★ **PROVED — AND THE THREE REFUSALS ARE ATTRIBUTABLE.**  Each configuration differs from an
admissible one in exactly ONE clause, so `lookupNfalse`'s disjuncts 2–4 are caused by the clause
named and not by a pile-up.  (`negative-control-must-be-attributable`.) -/
theorem lookupW_refusals_are_attributable :
    ¬ LookupW [1, 2, 3] 10 2 2 0 2 4 1 6
      ∧ ¬ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 0 6
      ∧ ¬ LookupW [5, 2, 3, 0] 10 2 2 0 2 4 1 6
      ∧ LookupW [1, 2, 3, 0] 10 2 2 0 2 4 1 6 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have := h.hlen; norm_num at this
  · have := h.hstride; omega
  · have := h.hword 0 (by norm_num); norm_num at this
  · exact LookupW.mk (by omega) (by omega) (by norm_num)
            (by intro k hk; interval_cases k <;> norm_num)
            (by omega) (by omega) (by omega) (by omega) (by norm_num)

/-- ★ **PROVED — THE COUNT SEES THE TABLE** (disjunct 5 of `lookupNfalse`).  Two one-bit tables at
`d = 1, W = 1` differ by two Cliffords, so no table-blind cost expression can satisfy
`lookupRcount`. -/
theorem lookupCost_sees_the_table :
    (lookupCost 1 1 [1, 1]).cliff = 10 ∧ (lookupCost 1 1 [0, 0]).cliff = 8 := by
  constructor <;> rfl

/-- ★★★★★ **PROVED — `N_refuted`.  ALL FIVE NAMED CONFIGURATIONS ARE FALSE, AND THIS IS NO LONGER
AN OBLIGATION.**

⚠★ **THIS THEOREM IS A LEDGER CORRECTION, 2026-08-15.**  `LookupObligations` used to carry
`N_refuted : ¬ lookupNfalse` as a ninth field, with a docstring saying — correctly — *"THIS FIELD IS
NOT OWED — IT IS ALREADY PROVED, AND LEAVING IT HERE OVERSTATES THE LEDGER"*, and §11 item 8 repeated
it.  Both were right, and the situation is the exact mirror of the defect class this file audits
elsewhere: a record that claims to owe MORE than it does is as inaccurate as one that claims to owe
less, and it is worse in one respect — it makes `lookupSpec` look further from applicable than it is,
so a reader cannot tell which obligations are the real blockers.  ⇒ proved here, field DELETED, and
`lookupSpec` now supplies it itself.  ⚠ **THE BUNDLE IS SEVEN FIELDS.**  This line used to read
"eight fields, not nine": the DELETION was right and the ARITHMETIC was wrong — count them at §9
(`lowers`, `loopsLive`, `S_holds`, `A_holds`, `R_holds`, `R_depth_holds`, `N_moves_holds`).
Corrected 2026-08-16, by the lane that discharged four of the seven
(`FormalRV/QParamSpec/LookupStructure.lean`).

Nothing new is proved: the five disjuncts were already discharged, one theorem each, and this
assembles them.  That it is four lines is the point — the cost of the overstatement was never the
proof.

* (1) `lookupProg_is_not_comReady` — the unelaborated program is not `comReady`.
* (2)(3)(4) `lookupW_refusals_are_attributable` — the arity, stride and word traps, each refused by
  the one clause it violates.
* (5) `lookupCost_sees_the_table` — `cliff` `10` vs `8`, so the two `Cost` records differ and no
  table-blind cost expression can satisfy `lookupRcount`.

★ Note (5) is discharged through `congrArg Cost.cliff`: the disjunct is an equation between `Cost`
RECORDS and the control gives one FIELD, so the step that refutes it is projection — not `decide` on
a structure, which is what a `Cost`-level equality invites. -/
theorem lookup_N_refuted : ¬ lookupNfalse := by
  rintro (h | h | h | h | h)
  · rw [lookupProg_is_not_comReady] at h; exact Bool.noConfusion h
  · exact lookupW_refusals_are_attributable.1 h
  · exact lookupW_refusals_are_attributable.2.1 h
  · exact lookupW_refusals_are_attributable.2.2.1 h
  · have hc := congrArg Cost.cliff h
    rw [lookupCost_sees_the_table.1, lookupCost_sees_the_table.2] at hc
    omega

/-- ⚠★★★★★ **PROVED — THE RELEASE MEASURES THE ADDRESS.**  On OUR elaborate, at `d = 1`:

* the program measures exactly one wire, `1` — which is `ancBase`;
* the only `CCX` writing wire `1` has controls `(3, 0)` — which are `ctrl` and `addrBase`;
* and `X(ctrl)` holds wire `3` at `|1⟩`.

⇒ the measured wire carries `ctrl ∧ addr₀ = addr₀`.  This is the semantic defect of the header, as a
fact about the exercise's own circuit rather than about a gadget in another file.  The channel-level
half is `GE2021QROMReleaseDefect.release_hypothesis_fails` and
`…any_two_selected_branches_with_different_addr_decohere`. -/
theorem lookup_release_measures_the_address :
    measuredWires (lookupElab demoTbl 1 1 0 1 2 1 3) = [1]
      ∧ ccxControlsOn 1 (lookupElab demoTbl 1 1 0 1 2 1 3) = [(3, 0)] := by
  constructor <;> rfl

/-- ⚠ **PROVED — RESIDUAL (b): `GadgetSpec.loopsLive` IS VACUOUS, ON THE ELABORATE *AND* ON THE
SOURCE.**  A third instance of `SPECS.md` (D3).

⚠ **THE TWO CONJUNCTS HAVE DIFFERENT CAUSES, AND ONLY ONE OF THEM IS ABOUT `lookup`.**
* Conjuncts 1–2 (SOURCE, at `d = 0` and at `W = 0`): `lookup`'s only loop is inside a gadget BODY,
  and `loopsRun`'s catch-all returns `true` on `.call` — so the source-level repair DJ and Shor use
  cannot see either degenerate point HERE.  This one is lookup-specific.
* Conjunct 3 (ELABORATE): ⚠ **this is not about `lookup` at all.**  `Circ.instantiate` unrolls
  every loop into a `seq` chain, so a fully-fuelled elaborate has no loop node and
  `loopsRun … (elabAt …)` is `true` for EVERY program — `GadgetSpec.loopsLive` as written can never
  fail for any lane.  Stating it as a lookup finding would be a category error.

The guard that bites here is `W` (`hd`, `hW`). -/
theorem lookup_loopsLive_is_vacuous :
    loopsRun (lookupAenv demoTbl) (lookupEnv 0 0 0 0 0 1 0) lookupProg = true
      ∧ loopsRun (lookupAenv demoTbl) (lookupEnv 2 0 0 2 4 1 6) lookupProg = true
      ∧ loopsRun (lookupAenv demoTbl) (lookupEnv 2 0 0 2 4 1 6)
          (lookupElab demoTbl 2 0 0 2 4 1 6) = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- ⚠★ **PROVED — `d = 0` IS A REAL DEGENERACY, NOT AN ASSUMED ONE.**  The elaborate has ZERO
Toffoli and ZERO measurements: no unary tree, no ancilla, no release.  There is ONE address, so `S`
is a claim about a single branch and its coherence content is empty.  ★ This is why `LookupW.hd` is
a clause and not a convenience — the standing rule that a zero-trip witness must be SHOWN to
degenerate. -/
theorem d_zero_is_a_real_degeneracy :
    (Circ.cost? (lookupEnv 0 2 0 0 0 1 2) (lookupAenv demoTbl)
        (lookupElab demoTbl 0 2 0 0 0 1 2)).map (fun c => (c.toff, c.meas)) = some (0, 0) := by
  rfl

/-- ⚠★ **PROVED — `W = 0` IS A REAL DEGENERACY TOO.**  At `W = 0` the elaborate is the SAME TERM for
two tables with nothing in common, and the cost agrees: the read writes nothing, so every `S` would
hold of a circuit that never touched the data.  At `W = 1` the same two tables already cost
DIFFERENTLY (`24` vs `22` Cliffords), so the degeneracy is exactly at `W = 0` and not a general
insensitivity.  Hence `LookupW.hW`. -/
theorem W_zero_is_table_blind :
    lookupElab [1, 2, 3, 0] 2 0 0 2 4 1 6 = lookupElab [0, 0, 0, 0] 2 0 0 2 4 1 6
      ∧ (lookupCost 2 0 [1, 2, 3, 0]).cliff = (lookupCost 2 0 [0, 0, 0, 0]).cliff
      ∧ (lookupCost 2 1 [1, 2, 3, 0]).cliff = 24
      ∧ (lookupCost 2 1 [0, 0, 0, 0]).cliff = 22 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **PROVED — SHARPENING 1: THE LANGUAGE CANNOT SEE A SHORT TABLE.**  `[1,2,3]` and
`[1,2,3,0]` elaborate to the SAME TERM at `d = 2`, because `List.getD` pads with `0`.  So
`LookupW.hlen` is refusing something that is genuinely invisible downstream — the arity-truncation
class, on this program. -/
theorem short_table_is_indistinguishable :
    lookupElab [1, 2, 3] 2 2 0 2 4 1 6 = lookupElab [1, 2, 3, 0] 2 2 0 2 4 1 6 := by rfl

/-- ⚠★★ **PROVED — SHARPENING 2: THE SECOND TRUNCATION TRAP.**  `T[0] = 5` and `T[0] = 1` elaborate
to the SAME TERM at `W = 2`: bit 2 of `5` is silently dropped.  Hence `LookupW.hword`. -/
theorem overwide_word_is_indistinguishable :
    lookupElab [5, 2, 3, 0] 2 2 0 2 4 1 6 = lookupElab [1, 2, 3, 0] 2 2 0 2 4 1 6 := by rfl

/-- ⚠★ **PROVED — SHARPENING 3: `posStride = 0` COLLAPSES THE TARGET BAND.**  At stride `0` the wire
`posBase + 1` is never touched, so both word bits land on `posBase` and cancel.  Hence
`LookupW.hstride`. -/
theorem stride_zero_collides :
    ((Circ.wires (lookupEnv 2 2 0 2 4 0 6) (lookupAenv [3, 3, 3, 3])
        (lookupElab [3, 3, 3, 3] 2 2 0 2 4 0 6)).contains 5 = false)
      ∧ ((Circ.wires (lookupEnv 2 2 0 2 4 1 6) (lookupAenv [3, 3, 3, 3])
          (lookupElab [3, 3, 3, 3] 2 2 0 2 4 1 6)).contains 5 = true) := by
  refine ⟨by rfl, by rfl⟩

/-- ★ **PROVED — THE FUEL IS NOT ARBITRARY, AND IT IS LINEAR IN `d`.**

The threshold `Circ.toBaseCom` actually needs is `comReady` (no `.call`, no `.inv`, no `.prim` —
`GateLangLower.lean:49`); the elaborate at `6d + 10` is additionally `isGround`, and that stronger
margin is what `lookupFuel` takes.  Below: at `6d + 3` the program is NOT `comReady` — an
under-fuelled elaboration would make `lookup_W` FAIL, not weaken it.  (⚠ `6d + 7` here was the
SUPERSEDED program's number.)

⚠ WHAT THIS THEOREM DOES **NOT** SAY.  It brackets the `comReady` threshold between `6d + 3`
(insufficient) and `6d + 7` (sufficient) at two widths, and nothing more.  An earlier version of
this docstring asserted that `comReady` "arrives at `6d + 4`"; NOTHING here or in §10b pins that,
and it is removed rather than left as an uncompiled number (adversarial review 2026-08-14).

★★★ **SUPERSEDED 2026-08-16 — THE `isGround` HALF IS NOW A THEOREM, AND ∀-PARAMETRIC.**  This
paragraph used to read *"the `isGround` half is a `#guard` in §10b rather than a theorem: the kernel
does not reduce `FormalRV.QParam.isGround` on these terms (`rfl` fails)"*.  That diagnosis was right
about `rfl` and wrong about the conclusion: the route is not REDUCTION but INDUCTION on the
recursion, and `FormalRV/QParamSpec/LookupStructure.lean`'s `segCall_OKb` / `lookupElab_isGround` take it
at ABSTRACT `d`, `W`, layout and table.  ⚠ This theorem is not thereby obsolete — it is the only
kernel-checked NEGATIVE control (`comReady` FAILS at `6d + 3`), and `lookupElab_isGround` says
nothing about insufficiency. -/
theorem lookup_fuel_threshold :
    (Circ.instantiate lookupGenv (lookupAenv demoTbl) 3
        (lookupEnv 0 2 0 0 0 1 2) lookupProg).comReady = false
      ∧ (lookupElab demoTbl 0 2 0 0 0 1 2).comReady = true
      ∧ (Circ.instantiate lookupGenv (lookupAenv demoTbl) 9
          (lookupEnv 1 1 0 1 2 1 3) lookupProg).comReady = false
      ∧ (lookupElab demoTbl 1 1 0 1 2 1 3).comReady = true := by
  refine ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- ⚠★★ **PROVED — RESIDUAL (a): `rknown` MUST CARRY `d`, AND `W` MUST NOT BE IN IT.**

* With `rknown = []` the partial evaluation still contains a `.call` (the recursion cannot unfold)
  and `Circ.costSym` is therefore `none` — `R_holds` would be unsatisfiable.
* With `rknown = [("d", d)]` it is call-free and the symbolic cost EXISTS.
* And the resulting `CostExpr` is NOT `d`-independent: evaluated at an environment binding a
  different `d` it gives a different number.  That is why `lookupRcount` fixes the environment's
  `"d"` instead of quantifying over it. -/
theorem rknown_must_carry_d :
    (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv demoTbl) [] (lookupRfuel 1) lookupProg)).isNone
        = true
      ∧ (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv demoTbl) (lookupRknown 1)
          (lookupRfuel 1) lookupProg)).isSome = true := by
  refine ⟨by rfl, by rfl⟩

/-! ## §9. THE OBLIGATIONS AND THE ASSEMBLER

⚠ The assembler compiles TODAY, with no `sorry`: the obligations are hypotheses, not axioms, and
their types are the record's field types at Lookup's field values.  A missing or mis-quantified line
would be a TYPE ERROR here, which is the whole point of turning prose into a record.

⚠ It is still not APPLIED: `S_holds` is the coherent load ∀ `dim`, ∀ layout, ∀ `W`, and NOT ONE
point is proved.  ⚠⚠★ This said *"only the demo point is proved (§10a-ter)"*; that changed on
2026-08-18 when the demo-point theorem was withdrawn (§10a-ter-bis).  The 2026-08-16 reading — that
the blocker had turned from a REFUTATION into an OPEN PROOF — still holds for the DATA content, but
`lookupS` itself is now UNSATISFIABLE by any recording release and `lookupS_recorded` (§4-bis) is
the line a proof should aim at.  Those are three different ledger entries and the file must not be
read as if they were one. -/

/-- **THE OBLIGATION BUNDLE** — the honest ledger of what is NOT proved.  One field per PROOF field
of `GadgetSpec`, and nothing else.  ⚠ There is deliberately NO `loopsLiveSource` field: DJ and Shor
add one because their source-level guard bites, and §8 proves that here it does not. -/
structure LookupObligations (d : Nat) (tbl : List Nat) : Prop where
  /-- `GadgetSpec.lowers` — the program LOWERS at every `W`-admitted point, and does ≥ 1 operation. -/
  lowers : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    ∃ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
        (lookupAenv tbl) dim env 0 = some C ∧ 0 < comOps C
  /-- `GadgetSpec.loopsLive`.  ⚠ VACUOUS — `lookup_loopsLive_is_vacuous`. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    loopsRun (lookupAenv tbl) env
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg) = true
  /-- `GadgetSpec.S_holds` — §4-bis's RECORD-SLICED coherent load.  ⚠ OPEN, and NOT PROVED AT ANY
      POINT.

      ⚠⚠★★★★★★ **THE FIELD WAS `lookupS` UNTIL 2026-08-20 AND THAT WAS A FALSE CLAUSE, NOT A HARD
      ONE.**  `lookupS_fails_at_the_shipped_lowering` and `lookupS_holds_is_refuted_at_demoTbl`
      (`FormalRV/QParamSpec/LookupStructure.lean`) PROVE the old field uninhabited at
      `(d, tbl) = (1, demoTbl)`, and the reason is structural — Gidney's X-basis measured
      AND-uncompute performs `2^d − 1` measurements, `Circ` keeps record slots and qubit wires in
      ONE index space, so the output is rank `≥ 2` on the record band while `lookupS` demands a
      rank-ONE density whose record wires read `f`.  No layout repairs that.  ⇒ EVERYTHING that
      hung off the old clause was VACUOUS, which is strictly worse than an open obligation.  The
      field now carries `lookupS_recorded`, the reading a recording release CAN meet, at the band
      the release actually writes.  ⚠ This is NOT a weakening: the data content — same `α`, same
      phases, same cross-address coherences, one rank-one `outVec` per record pattern — is
      unchanged, and §4-bis's docstring says why a decoherent loader still fails it. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C
  /-- `GadgetSpec.A_holds` — §5, all three clauses including the not-clean one. -/
  A_holds : ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → lookupA d tbl dim env
  /-- `GadgetSpec.R_holds` — the symbolic cost exists and is §6's closed form.  ★ Unlike Grover and
      Shor, this one is SATISFIABLE: `rknown_must_carry_d` shows the walk succeeds. -/
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
      lookupProg) = some ce ∧ lookupRcount d tbl ce
  /-- `GadgetSpec.R_depth_holds` — §6's no-parallelism claim. -/
  R_depth_holds : lookupRdepth d tbl
  /-- `GadgetSpec.N_moves_holds` — §7's address-dependent movement.

  ★ **AND THERE IS NO `N_refuted` FIELD.**  There used to be, carrying `¬ lookupNfalse`, with a
  docstring saying it was not owed.  It is now the THEOREM `lookup_N_refuted` (§8) and `lookupSpec`
  supplies it directly, so the bundle is SEVEN fields (⚠ this said EIGHT and was miscounted).
  ⇒ every remaining field is a real blocker, which is what makes this ledger readable.

  ★★ 2026-08-16 — FOUR OF THE SEVEN ARE DISCHARGED, in `FormalRV/QParamSpec/LookupStructure.lean`:
  `lowers` and `loopsLive` ∀-parametrically (off an induction on the `unaryQROMSegCoh` recursion),
  `N_moves_holds` outright (which CLOSES `lookup_N`), and `A_holds` GIVEN `S_holds`.  ⚠ `loopsLive`
  is bookkeeping (§8 proves the field cannot fail) and `A_holds` is a corollary, not an independent
  proof.  THREE are owed: `S_holds`, `R_holds`, `R_depth_holds`. -/
  N_moves_holds : lookupNmoves

/-- **★★★★★★ THE DELIVERABLE.**  `FormalRV/QParamSpec/SPECS.md` §4 as an inhabitant of the spec record —
modulo exactly the obligations above, and nothing else.  A FAMILY indexed by the address width and
the table (residual (a)); every one of the five categories is a FIELD. -/
noncomputable def lookupSpec (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    GadgetSpec where
  name          := "lookup"
  prog          := lookupProg
  genv          := lookupGenv
  aenv          := lookupAenv tbl
  fuel          := lookupFuel d
  W             := lookupW d tbl
  -- ⚠★★★★★★ 2026-08-20 — the `S` COLUMN IS `lookupS_recorded`, NOT `lookupS`.  See
  -- `LookupObligations.S_holds` for the refutation that forced the change.  `lookupS` survives one
  -- section below as the REFUTED historical statement, with its four refutations attached.
  S             := lookupS_recorded d tbl
  lowers        := h.lowers
  loopsLive     := h.loopsLive
  S_holds       := h.S_holds
  A             := lookupA d tbl
  A_holds       := h.A_holds
  rknown        := lookupRknown d
  rfuel         := lookupRfuel d
  R_count       := lookupRcount d tbl
  R_holds       := h.R_holds
  R_depth       := lookupRdepth d tbl
  R_depth_holds := h.R_depth_holds
  N_moves       := lookupNmoves
  N_moves_holds := h.N_moves_holds
  N_false_at    := lookupNfalse
  N_refuted     := lookup_N_refuted

/-- **PROVED — THE SPEC CARRIES *THIS* CIRCUIT.**  By `rfl`, so no restatement can drift. -/
theorem lookupSpec_prog (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    (lookupSpec d tbl h).prog = FormalRV.QParamSpec.Programs.lookup := rfl

/-- **PROVED — AND *THIS* TABLE.**  `aenv` is a field, so the table is part of the spec rather than
an assumption about an unnamed environment — the field `CircuitCert` has and `LoweringCert` needed
(`Norm.lean:127`). -/
theorem lookupSpec_aenv (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl) :
    (lookupSpec d tbl h).aenv = lookupAenv tbl := rfl

/-- ⚠⚠ **NOT A PAYOFF — A CONDITIONAL WITH AN ANTECEDENT THIS FILE ARGUES IS UNSATISFIABLE.**

At every `W`-admitted point the elaboration of `FormalRV.QParamSpec.Programs.lookup` lowers, does at least one
operation, and satisfies `lookupS_recorded` — *given* `h : LookupObligations d tbl`.  ⚠ It said
`lookupS` until 2026-08-20; that clause is REFUTED (`LookupObligations.S_holds`), so the antecedent
was not merely unproved but uninhabitable, and everything here was vacuous for a second reason on
top of the first.  ⚠ `LookupObligations`
contains `S_holds`, which is UNPROVED, so `h` cannot be supplied today and this theorem (like
`lookupSpec_prog` and `lookupSpec_aenv`) says nothing about the program.  It is kept because it
type-checks the record's field shapes; it is NOT evidence.  ⚠ Three of the `#verify_clean` ACCEPTs
below are these — a reader counting green marks is counting three vacuous conditionals
(`bundle-inhabited-but-step-unsatisfiable`).  ⚠★ Until 2026-08-16 the antecedent was worse than
unproved, it was REFUTED; that is fixed, and the honest word is now "unproved".  Corrected from
"THE PAYOFF, FOR FREE" by adversarial review 2026-08-14. -/
theorem lookupSpec_S_on_the_circuit (d : Nat) (tbl : List Nat) (h : LookupObligations d tbl)
    (dim : Nat) (env : VarEnv) (hw : lookupW d tbl dim env) :
    ∃ C : BaseCom dim,
      (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
          (lookupAenv tbl) dim env 0 = some C
        ∧ 0 < comOps C ∧ lookupS_recorded d tbl dim env C :=
  GadgetSpec.S_on_the_circuit (lookupSpec d tbl h) dim env hw

/-! ## §10. THE ∀-`d` READING, AND THE `#guard` SANITY CHECKS

`#guard` at small scale is the sanity check the spec is NOT stated as (`SPEC_NORM.md` rule 1); the
`def`s of §2–§7 are the claim. -/

/-- ★ **THE ∀-`d` RESOURCE READING, RECOVERED BY QUANTIFYING OVER THE FAMILY.**  Residual (a) fixes
`d` inside one record; this states what the family says.  ⚠ Its hypothesis is the whole family of
`R_holds`, so it is not free — it is the shape a ∀-`d` proof must deliver.

★★★★★★ **DISCHARGED 2026-08-20 — `FormalRV/QParamSpec/LookupResource.lean`'s
`lookup_R_count_at_every_d_holds`.**  ⚠ The two hypotheses (`1 ≤ d`, `tbl.length = 2^d`) are NOT
used: the proof holds at every `d` including `0` and at every `tbl` including a short one, because
`R` reads the table only through `lookupAenv`'s total padding function.  They are kept in the
statement, unweakened, so this `def` is still the shape §11 item 3 named. -/
def lookup_R_count_at_every_d : Prop :=
  ∀ (d : Nat) (tbl : List Nat), 1 ≤ d → tbl.length = 2 ^ d →
    ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
        lookupProg) = some ce ∧ lookupRcount d tbl ce

/-! ### §10a. The five obligations, named per `SPEC_NORM.md` §7.

Each is the record's field type at Lookup's field values; a proof lane turns each `def … : Prop`
into a `theorem` of the same name-stem. -/

/-- **`lookup_W`** — the program lowers and does something at every `W`-admitted point, and no loop
is empty.  ⚠ The second conjunct is vacuous here (residual (b)). -/
def lookup_W (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env →
    (∃ C : BaseCom dim,
        (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
          (lookupAenv tbl) dim env 0 = some C ∧ 0 < comOps C)
      ∧ loopsRun (lookupAenv tbl) env
          (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg) = true

/-- **`lookup_S`** — the RECORD-SLICED coherent load, on the program's own lowering.  ⚠ OPEN AT
EVERY POINT.

⚠⚠★★★★★★ **THIS `def` NAMED `lookupS` UNTIL 2026-08-20, AND THAT MADE IT A FALSE OBLIGATION.**  The
old reading is refuted at `(1, demoTbl)` on the SHIPPED lowering
(`LookupStructure.lookupS_fails_at_the_shipped_lowering`) and at the SUPERSEDED one
(`lookupOLD_S_false_at_demo`), for two different reasons; the first is structural and no layout
repairs it.  The line now targets `lookupS_recorded` (§4-bis).  ⚠ It is still FALSE of the
superseded Z-basis program — `lookupS_recorded_fails_at_the_old_lowering` (§10a-bis) is the
attributable negative control that this `def` has CONTENT at `d = 1`, and `lookupW_is_inhabited`
is what stops that control from being read at an empty premise. -/
def lookup_S (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProg).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS_recorded d tbl dim env C

/-- **`lookup_A`** — the unary ancillas are clean, and the held control wire is honestly NOT. -/
def lookup_A (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → lookupA d tbl dim env

/-- **`lookup_R_count`** — the record's `R_holds` shape: one symbolic expression, the closed form of
§6 at every word width and every layout.

★★★★★★ **DISCHARGED 2026-08-20, ∀ `d` AND ∀ `tbl` — `LookupResource.lookup_R_count_holds`.**  The
`CostExpr` is the OUTPUT of the shipped `Circ.costSym` on the shipped
`Circ.pevalAt … (lookupRknown d) (lookupRfuel d) lookupProg`; nothing here is pinned, sliced or
restated.  ⇒ `lookupSpec_fourSlotsFilled` is superseded by
`LookupResource.lookupSpec_fiveSlotsFilled`, which owes `hS` and `hRdepth` only. -/
def lookup_R_count (d : Nat) (tbl : List Nat) : Prop :=
  ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv tbl) (lookupRknown d) (lookupRfuel d)
      lookupProg) = some ce ∧ lookupRcount d tbl ce

/-- **`lookup_R_depth`** — depth equals the Toffoli count; no layer holds two gates. -/
def lookup_R_depth (d : Nat) (tbl : List Nat) : Prop := lookupRdepth d tbl

/-- **`lookup_N`** — a state the gadget moves, AND all five named configurations are false. -/
def lookup_N : Prop := lookupNmoves ∧ ¬ lookupNfalse

/-- ★★★ **PROVED — HALF OF `lookup_N` IS CLOSED, AND THE OTHER HALF IS NAMED.**

`lookup_N` is a conjunction and exactly one conjunct is still owed.  Stating that as an `Iff` rather
than leaving it to be re-derived is what stops the `N` line from reading as one undifferentiated
obligation: `lookup_N_refuted` (§8) discharges the whole `N_false_at` half outright, so `lookup_N` is
`lookupNmoves` and nothing else.

⚠ This does NOT make `N` cheap.  `lookupNmoves` is the semantic half — it asserts an `outcomeProb` of
`0` on one input and `1` on another, on the real lowering — and it is the half that needs `c_eval`.
The point of the `Iff` is that the two halves have completely different costs and the conjunction hid
that. -/
theorem lookup_N_iff_moves : lookup_N ↔ lookupNmoves :=
  ⟨fun h => h.1, fun h => ⟨h, lookup_N_refuted⟩⟩

/-! ### §10a-bis. ⚠⚠★★★★★★ THE RELEASE REPAIR, AND ITS ATTRIBUTABLE NEGATIVE CONTROL

★★ **THIS SECTION USED TO BE THE REFUTATION OF `lookup_S`.  IT IS NOW THE CONTROL THAT MAKES THE
REPAIR ATTRIBUTABLE.**  Nothing here is weaker than it was: every theorem the refutation proved is
still proved, at the same configuration, with the same mechanism — but about
`lookupProgOLD`, the program `Exercise/programs/Lookup.qprog` shipped until 2026-08-16, rather than
about the one it ships now.

## WHICH WAS WRONG, THE SPEC OR THE PROGRAM — AND WHY

`lookupS` (§4) is the COHERENT load.  It is the RIGHT specification and it was NOT weakened:

* A QROM read that is only correct per-address is a CLASSICAL table lookup, and the unary-iteration
  construction of Babbush et al. / GE2021 exists precisely to make the read coherent — the address
  register is in superposition at every call site in `Gidney2025Paper.lean` and
  `GE2021Paper.lean`.  A spec that dropped the cross terms would be satisfied by a loader that
  measured the address first, which is the very thing the construction is designed not to do.
  `lookup_S_classical` (§4) is that weaker reading, kept unproved and unused so the substitution
  cannot happen silently.
* The Z-basis `Circ.mz` release is ALSO not paper-faithful.  The paper GE2021 cites for the
  AND-uncompute is Gidney 2018 (arXiv:1709.06648), whose release is the **X-basis** measurement plus
  a classically-controlled `CZ` — exactly `unaryQROMSegCoh`.  So the shipped program was not "a
  faithful program failing an over-strong spec"; it was an UNFAITHFUL program.
* The repo had already made the same call once, on the same defect class, with owner authorisation:
  `measAdder`'s release was corrected from `Circ.mz` to `measANDNRelease` on 2026-08-14, and the
  superseded Z-basis form survives only as `zBasisReleaseOLD`.  Lookup was the uncorrected instance.

⇒ **THE PROGRAM WAS WRONG.**  `Exercise/programs/Lookup.qprog` now calls `unaryQROMCoh` /
`unaryQROMSegCoh` — the SAME recursion, the SAME leaf, the SAME twelve parameters, and Gidney's
X-basis measured AND-uncompute in place of `Circ.mz`.  ⚠ **NO FROZEN FILE WAS EDITED**: both
gadgets already existed in `FormalRV/Shor/Program/GidneyPrograms.lean`, shipped 2026-07-30 for
exactly this repair, so the change is one word in the `.qprog` source and its two surface ports.

⚠ **AND ONE RESOURCE LINE DID MOVE, AS §11 item 1 predicted.**  The release goes from
`measure ; cif (X)` (1 Clifford) to `H ; measure ; cif (H ; CX ; H ; X)` (5 Clifford), so the
per-node Clifford tally goes `3 → 7` and `lookupCost.cliff` is now `7(2^d − 1) + 1 + Σ popcount`.
`t`, `toff`, `rot`, `meas`, `toffoliDepth` and `maxLayerWidth ≤ 1` are all UNCHANGED — measured, not
assumed (§10b).  The elaboration fuel also moved, `6d + 7 → 6d + 10`, because the release body is
longer; §10b pins the new measured minima (`6, 16, 22, 28`) from both sides.

## WHAT THIS SECTION STILL PROVES, AND WHY IT MUST

A repair that deletes its own evidence is unfalsifiable.  So the old object is KEPT, by name, and
every step of the old refutation is re-run against it:

1. `demoComOLD_is_the_lowering` (`rfl`) — the OLD canonical path's own output.
2. `oldRelease_reads_the_address` — its reversible prefix's own `c_eval` leaves wire `1` holding the
   ADDRESS BIT.  ★ 2026-08-16: restated on `c_eval` (it used to be a bare `dSem` equation); `dSem`
   now occurs ONLY as the label on the RHS of `demoPreOLD_channel` / `constPreOLD_channel`, which is
   the sanctioned label-function pattern, so this section asserts no second semantics.
3. `oldCross_block_dies` — ∀ two labels disagreeing there, the OLD channel sends `|g⟩⟨h|` to `0`.
4. `oldChannel_is_the_mixture` — ⇒ the OLD program outputs a rank-TWO mixture.
5. `lookupOLD_S_false_at_demo` / `lookupOLD_S_false_at_a_constant_table` — ⇒ `lookup_S_OLD` is FALSE,
   at the file's own admissible configuration and at a CONSTANT table, so the defect is the release
   and not the data.

⚠⚠ This read *"Read together with §10a-ter's `lookup_S_holds_at_demo`, this is an ATTRIBUTABLE
repair: ONE spec, ONE configuration, TWO programs differing in ONE gadget name, and the spec
separates them."*  The positive half is withdrawn (§10a-ter-bis), so what stands is the refutation
alone: this section says the SUPERSEDED program fails `lookupS`, and says nothing about the shipped
one.  `lookup_S_stands_open` is the theorem that carries exactly that much.

⚠ **WHAT IS STILL NOT PROVED.**  `lookup_S d tbl` in full (∀ `dim`, ∀ layout, ∀ `W`, ∀ `d`) is NOT
proved, and `LookupObligations` is NOT inhabited — see §11 item 1.  The two theorems
`lookupObligations_false_at_demo` and `lookupObligations_false_at_constant_table` are GONE, because
they were about the shipped program's `S_holds` and are no longer true of it; what replaces them is
not a proof of the bundle but the honest statement that the blocker they recorded has been removed.
-/

section ReleaseControl

open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf dRev_pair_channel
  mzChan_kills_disagreeing_blocks)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dRev dFrag dSem dSafeB dSafe_of_dSafeB
  dFrag_channel_dSem)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (mzChan)
open FormalRV.Framework.BaseCom (c_eval_add c_eval_smul)

/-- ⚠★★★★★ **THE SUPERSEDED PROGRAM.**  `FormalRV.QParamSpec.Programs.lookup` exactly as it stood until
2026-08-16: the same `X(ctrl)` and the same ten arguments, calling the Z-basis-release gadget
`unaryQROM` instead of `unaryQROMCoh`.  Written out here rather than cited, so the negative control
below is a theorem about an object that exists in this file.

⚠ **ITS LAST ARGUMENT MOVED WITH THE SHIPPED PROGRAM'S, 2026-08-19: `GExpr.var "cb"` ⟶
`GExpr.add (GExpr.var "ctrl") (GExpr.lit 1)`.**  That is NOT a change of the historical object's
meaning: MEASURED, `cb` is DEAD in `unaryQROM` (the Z-basis release's record slot IS the measured
wire), so `lookupElabOLD` is the same term at every record base and the whole §10a-bis circuit
column is untouched.  The edit exists only so that
`lookupProg_is_lookupProgOLD_with_the_coherent_release`'s "differ in EXACTLY ONE TOKEN" stays
literally true — otherwise the control would differ in two places and stop being attributable to
the release. -/
def lookupProgOLD : Circ :=
  Circ.seq (Circ.X (GExpr.var "ctrl"))
    (Circ.call "unaryQROM"
      [GExpr.var "d", GExpr.var "W", GExpr.var "addrBase", GExpr.var "ancBase",
       GExpr.var "posBase", GExpr.var "posStride", GExpr.var "ctrl", GExpr.lit 0, GExpr.lit 0,
       GExpr.add (GExpr.var "ctrl") (GExpr.lit 1)] MapExpr.idM)

/-- ★★★ **PROVED — THE TWO PROGRAMS DIFFER IN EXACTLY ONE TOKEN, THE GADGET NAME.**  `rfl` on the
shipped side, so this is not a description of the repair — it IS the repair, and a drift in
`LookupLegacy.prog` breaks it.  ⇒ every difference the theorems below detect is attributable to the
ancilla release and to nothing else.

⚠★★ **AND IT IS ALSO THE FILE'S PIN ON THE RECORD BASE, SINCE 2026-08-19.**  The tenth argument is
now the LITERAL `ctrl + 1` — the program's own declared qubit width — where it used to be
`GExpr.var "cb"`, a free parameter `lookupEnv` pinned to `0`.  This `rfl` is the one site that
fails LOUDLY if `FormalRV/Examples/Lookup/LookupLegacy.prog` and this file disagree about that; every other
consequence of a mismatch is silent, because an unbound `GExpr.var` evaluates to `0`. -/
theorem lookupProg_is_lookupProgOLD_with_the_coherent_release :
    lookupProg = Circ.seq (Circ.X (GExpr.var "ctrl"))
        (Circ.call "unaryQROMCoh"
          [GExpr.var "d", GExpr.var "W", GExpr.var "addrBase", GExpr.var "ancBase",
           GExpr.var "posBase", GExpr.var "posStride", GExpr.var "ctrl", GExpr.lit 0, GExpr.lit 0,
           GExpr.add (GExpr.var "ctrl") (GExpr.lit 1)] MapExpr.idM)
      ∧ lookupProgOLD ≠ lookupProg := by
  refine ⟨rfl, ?_⟩
  intro h
  exact absurd (congrArg (fun c => decide (c = lookupProgOLD)) h) (by decide)

/-- The OLD elaborate, at the same fuel law as the shipped one. -/
def lookupElabOLD (tbl : List Nat) (d W addrBase ancBase posBase posStride ctrl : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10)
    (lookupEnv d W addrBase ancBase posBase posStride ctrl) lookupProgOLD

/-- …and its lowering. -/
noncomputable def lookupLowerOLD (tbl : List Nat)
    (dim d W addrBase ancBase posBase posStride ctrl : Nat) : Option (BaseCom dim) :=
  (lookupElabOLD tbl d W addrBase ancBase posBase posStride ctrl).toBaseCom
    (lookupAenv tbl) dim (lookupEnv d W addrBase ancBase posBase posStride ctrl) 0

/-- **`lookup_S` READ AT THE OLD PROGRAM** — the shipped `def` of §10a with `lookupProg` replaced by
`lookupProgOLD` and NOTHING else changed.  `lookupS` itself is untouched: the spec is the same
object on both sides of the control. -/
def lookup_S_OLD (d : Nat) (tbl : List Nat) : Prop :=
  ∀ (dim : Nat) (env : VarEnv), lookupW d tbl dim env → ∀ C : BaseCom dim,
    (elabAt lookupGenv (lookupAenv tbl) (lookupFuel d env) env lookupProgOLD).toBaseCom
      (lookupAenv tbl) dim env 0 = some C → lookupS d tbl dim env C


/-! #### The `d = 1`, `tbl = demoTbl` configuration -/

/-- The demo elaborate's REVERSIBLE PREFIX — everything up to the release's `measure`.  Written out
rather than cited, and pinned to the elaborator by `demoPreComOLD_is_the_lowering`.  It is the term
`FormalRV/QParamSpec/Lookup.lean`'s own `#eval` of `lookupElabOLD demoTbl 1 1 0 1 2 1 3` prints, minus its
last two nodes: `X ctrl ; CCX ctrl addr anc ; (skip ; CX anc pos) ; CX ctrl anc ; (skip ; skip) ;
CX ctrl anc`. -/
def demoPreOLD : Circ :=
  Circ.seq (Circ.X (GExpr.lit 3))
    (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
      (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
        (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
          (Circ.seq (Circ.seq Circ.skip Circ.skip)
            (Circ.CX (GExpr.lit 3) (GExpr.lit 1))))))

/-- Its lowering. -/
noncomputable def demoPreComOLD : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.embedU (BaseUCom.CNOT 3 1))))))

/-- ★ **THE WHOLE LOWERED PROGRAM AT THE DEMO POINT.**  The last two nodes are the release, both on
wire `1 = ancBase`.

⚠★★ **RESTATED 2026-08-18 — THE FIRST RELEASE NODE GAINED A BODY.**  It used to read
`Com.meas 1 Com.cskip Com.cskip`, because `Circ.toBaseCom`'s `.measure q c` arm PATTERN-MATCHED THE
RECORD INDEX AWAY and emitted a bare collapse.  The lowering now honours the slot
(`GateLangLower.lean:108`) and emits `Com.meas q (embedU (X c)) cskip` — measure the qubit, XOR the
outcome into record slot `c`.  ⚠ THE SUPERSEDED PROGRAM IS UNAFFECTED IN MEANING: its release is
`Circ.mz (ancBase)` = `measure 1 1 ⨾ cif 1 (X 1)`, whose record slot IS the measured wire, so both
nodes are `CircMeasuredRailBridge.resetCell 5 1` and the pair is exactly `mzChan 5 1` — the same
channel the refutation below was always about.  Only the SPELLING of the first node moved. -/
noncomputable def demoComOLD : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)
                (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)))))))

/-- **PROVED — `demoComOLD` IS THE CANONICAL PATH'S OWN OUTPUT.**  By `rfl` on `elab → lower`, so the
refutation below is about the shipped lowering and not a transcription of it. -/
theorem demoComOLD_is_the_lowering : lookupLowerOLD demoTbl 5 1 1 0 1 2 1 3 = some demoComOLD := rfl

/-- **PROVED — and so is the prefix.** -/
theorem demoPreComOLD_is_the_lowering :
    demoPreOLD.toBaseCom (lookupAenv demoTbl) 5 demoEnv 0 = some demoPreComOLD := rfl

/-- **PROVED — THE SPLIT IS DEFINITIONAL.**  `c_eval` of a `useq` is composition, so the program's
channel IS the release cell after the prefix's.  No associativity lemma and no re-bracketing of the
lowered term: `rfl`. -/
theorem demoComOLD_splits (ρ : DensityMat 5) :
    c_eval demoComOLD ρ = c_eval (mzChan 5 1) (c_eval demoPreComOLD ρ) := rfl

/-- ★★ **BIT-LEVEL INJECTIVITY OF `pureOf`, BELOW THE WIDTH.**  The contrapositive of the shipped
`RecordedRelease.pureOf_ne_of_bit`, which is why it is four lines and not a re-proof.  ⇒ a `c_eval`
equation `c_eval C (pureOf dim f) = pureOf dim φ` PINS `φ` on every wire the register has, so a
statement about `φ` is a statement about the channel and not about a label function. -/
theorem pureOf_bit_eq {dim w : Nat} (hw : w < dim) {φ ψ : Nat → Bool}
    (h : pureOf dim φ = pureOf dim ψ) : φ w = ψ w := by
  cases hφ : φ w <;> cases hψ : ψ w
  · rfl
  · exact absurd h.symm
      (FormalRV.Shor.ProgramAdapters.RecordedRelease.pureOf_ne_of_bit dim w hw φ ψ hφ hψ)
  · exact absurd h
      (FormalRV.Shor.ProgramAdapters.RecordedRelease.pureOf_ne_of_bit dim w hw ψ φ hψ hφ)
  · rfl

/-- ★★★ **THE PREFIX'S CHANNEL, WITH ITS OUTPUT LABEL ON THE RIGHT-HAND SIDE.**  `dFrag_channel_dSem`
instantiated at `demoPreOLD` and transported along `demoPreComOLD_is_the_lowering`.

★ THIS IS THE ONLY PLACE `dSem` MAY APPEAR: as the label function on the RHS of a `c_eval` equation,
exactly the sanctioned pattern (`applyNat` is used the same way everywhere else in this tree).  Every
statement below is phrased on `c_eval` and quantifies its label, so no second semantics is asserted
about the superseded program — the refutation lives entirely on `elabAt → toBaseCom → c_eval`. -/
theorem demoPreOLD_channel (f : Nat → Bool) :
    c_eval demoPreComOLD (pureOf 5 f)
      = pureOf 5 (dSem (lookupAenv demoTbl) 0 demoPreOLD demoEnv f) := by
  obtain ⟨C, hC, hd⟩ :=
    dFrag_channel_dSem 5 (by norm_num) demoPreOLD rfl (lookupAenv demoTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCe : C = demoPreComOLD := Option.some.inj (hC.symm.trans demoPreComOLD_is_the_lowering)
  subst hCe
  exact hd f

/-- ⚠★★★★★ **PROVED — THE MEASURED WIRE HOLDS THE ADDRESS BIT, SEMANTICALLY.**

`lookup_release_measures_the_address` (§8) showed the measured wire is the target of a `CCX` whose
controls are `(ctrl, addrBase)`.  This is the other half: the reversible prefix's own CHANNEL, on the
two address branches, lands on a basis state whose wire `1` is `false` on `|addr = 0⟩` and `true` on
`|addr = 1⟩`.  ⇒ what the `Circ.mz` measures is the address.

★ Stated on `c_eval` with the output label EXISTENTIALLY quantified: `pureOf_bit_eq` shows the
equation pins `φ 1`, so this is neither weaker nor a claim on a second rail.  (It used to read
`dSem … 1 = false ∧ dSem … 1 = true`, a bare label equation with no `c_eval` in it.) -/
theorem oldRelease_reads_the_address :
    (∃ φ : Nat → Bool, c_eval demoPreComOLD (pureOf 5 (demoIn 0)) = pureOf 5 φ ∧ φ 1 = false)
      ∧ (∃ φ : Nat → Bool,
            c_eval demoPreComOLD (pureOf 5 (demoIn 1)) = pureOf 5 φ ∧ φ 1 = true) :=
  ⟨⟨_, demoPreOLD_channel (demoIn 0), rfl⟩, ⟨_, demoPreOLD_channel (demoIn 1), rfl⟩⟩

/-- ★★★★★★ **PROVED — THE PROGRAM ANNIHILATES EVERY CROSS-BRANCH BLOCK THAT DISAGREES ON THE
RELEASED WIRE.**  ∀ two labels `g`, `h`: if the prefix leaves them differing on wire `1`, the whole
channel sends `|g⟩⟨h|` to `0`.

★ Assembled from two shipped theorems, no new induction: `dRev_pair_channel` (the prefix is `dRev`,
so it carries a pair to a pair with a unit phase) and `mzChan_kills_disagreeing_blocks` (the release
cell kills a disagreeing block).  ⚠ Not vacuous: `oldRelease_reads_the_address` exhibits a pair
satisfying the hypothesis, and it is the pair the coherent load is about.

★ The disagreement hypothesis is stated on the PREFIX'S OWN `c_eval` EQUATION — `φg`/`φh` are the
labels that equation produces, and `pureOf_bit_eq` pins them — so the statement never leaves
`elabAt → toBaseCom → c_eval`.  Equivalent to the old `dSem …  ≠ dSem …` form (`demoPreOLD_channel`
supplies the two equations for EVERY `g`, `h`), so nothing is weakened. -/
theorem oldCross_block_dies (g h φg φh : Nat → Bool)
    (hg : c_eval demoPreComOLD (pureOf 5 g) = pureOf 5 φg)
    (hh : c_eval demoPreComOLD (pureOf 5 h) = pureOf 5 φh)
    (hne : φg 1 ≠ φh 1) :
    c_eval demoComOLD (f_to_vec 5 g * (f_to_vec 5 h)ᴴ) = 0 := by
  rw [pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hg.symm.trans (demoPreOLD_channel g)),
    pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hh.symm.trans (demoPreOLD_channel h))] at hne
  obtain ⟨Cp, ω, hCp, _hmod, hEq⟩ :=
    dRev_pair_channel 5 (by norm_num) demoPreOLD rfl (lookupAenv demoTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCpe : Cp = demoPreComOLD := Option.some.inj (hCp.symm.trans demoPreComOLD_is_the_lowering)
  subst hCpe
  show c_eval demoComOLD (outerOf 5 g h) = 0
  rw [demoComOLD_splits, hEq g h, c_eval_smul,
    mzChan_kills_disagreeing_blocks 5 1 (by norm_num) _ _ hne, smul_zero]

/-- The ideal load at address `k`, at the demo point — `lookupS`'s own `loadAt`, named. -/
def demoLoad (k : Nat) : Nat → Bool := loadAt demoTbl 1 1 0 2 1 3 k (fun _ => false)

/-- The two ideal outputs are DIFFERENT basis states — the address band still reads `k`.  MEASURED
at `dim = 5` (`funbool_to_nat` is BIG-ENDIAN, wire `0` most significant): `2` is `|00010⟩` = `ctrl`
alone; `22` is `|10110⟩` = `addr`, `pos`, `ctrl`.  ⚠ They were `1` and `11` at `dim = 4`; the
labels did not change, the WIDTH did, and every index doubles because the record wire `4` joins the
register at the least-significant end reading `false`. -/
theorem demoLoad_indices :
    funbool_to_nat 5 (demoLoad 0) = 2 ∧ funbool_to_nat 5 (demoLoad 1) = 22 := ⟨rfl, rfl⟩

/-- ★★★★★★ **PROVED — WHAT THE PROGRAM ACTUALLY DOES TO THE TWO-ADDRESS SUPERPOSITION: IT OUTPUTS
THE MIXTURE.**

On `|0,y⟩ + |1,y⟩` the channel gives `|0, y⊕T[0]⟩⟨0, y⊕T[0]| + |1, y⊕T[1]⟩⟨1, y⊕T[1]|` — the two
loaded branches with the RIGHT labels and the RIGHT weights, and with the two cross terms GONE.

⇒ The gadget is not wrong about the DATA; it is wrong about the COHERENCE, which is the whole
content of §4's `S`.  ★ This is the first statement in this file that is about the program's
semantics rather than about the shape of an obligation (§11 item 5).

★ The diagonal half is `CircMzFragment.dFrag_channel_dSem` (the whole elaborate is `dFrag`, release
included); the off-diagonal half is `oldCross_block_dies`; linearity is `c_eval_add`. -/
theorem oldChannel_is_the_mixture :
    c_eval demoComOLD (pureVec 5 (inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)))
      = pureOf 5 (demoLoad 0) + pureOf 5 (demoLoad 1) := by
  obtain ⟨C, hC, hdiag⟩ :=
    dFrag_channel_dSem 5 (by norm_num) (lookupElabOLD demoTbl 1 1 0 1 2 1 3) rfl
      (lookupAenv demoTbl) demoEnv 0 (dSafe_of_dSafeB rfl)
  have hCe : C = demoComOLD := Option.some.inj (hC.symm.trans demoComOLD_is_the_lowering)
  subst hCe
  have hin : inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoIn k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have hexp : pureVec 5 (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
      = (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ)
        + (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ) := by
    show (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
        * (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have hd0 : c_eval demoComOLD (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ)
      = pureOf 5 (demoLoad 0) := hdiag (demoIn 0)
  have hd1 : c_eval demoComOLD (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ)
      = pureOf 5 (demoLoad 1) := hdiag (demoIn 1)
  obtain ⟨φ0, hφ0, hb0⟩ := oldRelease_reads_the_address.1
  obtain ⟨φ1, hφ1, hb1⟩ := oldRelease_reads_the_address.2
  have hc1 : c_eval demoComOLD (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ) = 0 :=
    oldCross_block_dies _ _ φ0 φ1 hφ0 hφ1 (by simp [hb0, hb1])
  have hc2 : c_eval demoComOLD (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ) = 0 :=
    oldCross_block_dies _ _ φ1 φ0 hφ1 hφ0 (by simp [hb0, hb1])
  rw [hin, hexp, c_eval_add, c_eval_add, c_eval_add, hd0, hd1, hc1, hc2, add_zero, zero_add]

/-- ⚠⚠★★★★★★ **PROVED — THE SUPERSEDED LOWERING FAILS `lookupS`.**

The shipped `def` of §10a, negated, at the file's own admissible configuration
(`lookupW_is_inhabited`).  Nothing is weakened: `lookupS` is applied at `α ≡ 1` — the two-address
superposition — and its right-hand side is `pureVec` of a SUM, a rank-one operator whose `(1, 11)`
entry is `1`.  `oldChannel_is_the_mixture` says the left-hand side is the mixture, whose `(1, 11)`
entry is `0`.

⇒ `LookupObligations.S_holds` is not merely undischarged, it is UNDISCHARGEABLE, and `lookupSpec`
could never have been applied at this `(d, tbl)` while `unaryQROM` was the gadget.  ⚠ 2026-08-18:
this used to be *"the negative half of `the_release_is_exactly_what_S_separates`; the positive half
is `lookup_S_holds_at_demo`"* — there is no positive half any more (§10a-ter-bis).  `lookup_S_stands_open`
carries this refutation on its own. -/
theorem lookupS_fails_at_the_old_lowering : ¬ lookupS 1 demoTbl 5 demoEnv demoComOLD := by
  intro hS
  have hspec := hS 1 0 1 2 1 3 rfl lookupW_is_inhabited.1
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have hout : outVec demoTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoLoad 0) + f_to_vec 5 (demoLoad 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoLoad k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have e := hspec (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [oldChannel_is_the_mixture, hout] at e
  have hentry := congrFun (congrFun e (⟨2, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, f_to_vec_apply, demoLoad_indices.1, demoLoad_indices.2] at hentry
  norm_num at hentry

/-- **PROVED — …and therefore the OLD PROGRAM fails `lookup_S`'s own shape.**  One line, because the
work is in `lookupS_fails_at_the_old_lowering`: the OLD lowering at the demo point is
`demoComOLD_is_the_lowering`, so the `∀ C` of `lookup_S_OLD` is instantiated at it. -/
theorem lookupOLD_S_false_at_demo : ¬ lookup_S_OLD 1 demoTbl :=
  fun hS => lookupS_fails_at_the_old_lowering
    (hS 5 demoEnv lookupW_is_inhabited.2 demoComOLD rfl)

/-- **PROVED — …and therefore the FAMILY reading is false too.**  Residual (a) makes `lookupSpec` a
family indexed by `(d, tbl)`; one false member refutes the family. -/
theorem lookupOLD_S_not_universal :
    ¬ ∀ (d : Nat) (tbl : List Nat), 1 ≤ d → tbl.length = 2 ^ d → lookup_S_OLD d tbl :=
  fun h => lookupOLD_S_false_at_demo (h 1 demoTbl (le_refl 1) rfl)

/-! #### ⚠★★★★★★ THE ATTRIBUTABLE NEGATIVE CONTROL FOR THE *CORRECTED* `S` LINE — 2026-08-20

`lookupS_recorded` (§4-bis) became the record's `S` field on 2026-08-20 because `lookupS` is
REFUTED of the shipped lowering.  A replacement clause that no program can fail would be worse than
the clause it replaced, so the replacement is CONTROLLED here, at the one index where this file can
compute a channel: the SUPERSEDED Z-basis release still FAILS it, at `d = 1`, at a configuration
`lookupW_is_inhabited` shows is admissible.

★ WHY THE CONTROL IS ATTRIBUTABLE.  The two lowerings differ ONLY in the release
(`lookup_S_stands_open`'s second conjunct: `demoCom ≠ demoComOLD`), and the failure is located: the
Z-basis release DECOHERES, so `oldChannel_is_the_mixture`'s output has a ZERO `(2, 22)` entry, while
every record pattern of `lookupS_recorded`'s right-hand side keeps that cross-address block — the
`r = 0` summand carries it at weight `½`.  ⇒ the corrected line still separates a coherent loader
from a decoherent one, which is the entire content of `S`, and it is NOT weakened into
`lookup_S_classical` (which the mixture DOES satisfy). -/

/-- The `d = 1` ideal loads AT A RECORD PATTERN — `lookupS_recorded`'s own `loadAt`, with record
slot `ctrl + 1 = 4` carrying bit `r`.  ⚠ Not a second rail and not a new spec object:
`demoRec 0 k` IS `demoLoad k` (`demoRec_zero_is_demoLoad`, by `rfl`). -/
def demoRec (r k : Nat) : Nat → Bool :=
  loadAt demoTbl 1 1 0 2 1 3 k (writeAddr 4 1 r (fun _ => false))

theorem demoRec_zero_is_demoLoad (k : Nat) : demoRec 0 k = demoLoad k := by
  have h : writeAddr 4 1 0 (fun _ => false) = (fun _ => false) := by
    funext w; simp [writeAddr]
  rw [demoRec, h, demoLoad]

/-- The four labels of the `d = 1` recorded reading.  MEASURED at `dim = 5`: `funbool_to_nat` is
BIG-ENDIAN and wire `4` is its LEAST significant bit, so the `r = 1` patterns are the `r = 0` ones
plus one.  ⚠ `loadAt` never touches wire `4` — `writeAddr` writes `[0,1)`, `xorWord` writes `{2}`
and `setBit` writes `{3}` — which is the structural disjointness `LookupW.hdim` buys. -/
theorem demoRec_indices :
    funbool_to_nat 5 (demoRec 0 0) = 2 ∧ funbool_to_nat 5 (demoRec 0 1) = 22
      ∧ funbool_to_nat 5 (demoRec 1 0) = 3 ∧ funbool_to_nat 5 (demoRec 1 1) = 23 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★★ **PROVED — THE CORRECTED `S` LINE IS FALSE OF THE SUPERSEDED LOWERING.**

`lookupS_recorded`'s right-hand side at `α ≡ 1` is `½·|φ₀⟩⟨φ₀| + ½·|φ₁⟩⟨φ₁|`, where `φ_r` is the
two-address SUPERPOSITION carrying record bit `r`; its `(2, 22)` entry is `½`, because the `r = 0`
summand is exactly `pureVec (demoLoad 0 + demoLoad 1)`.  `oldChannel_is_the_mixture` says the
Z-basis channel outputs `|demoLoad 0⟩⟨demoLoad 0| + |demoLoad 1⟩⟨demoLoad 1|`, whose `(2, 22)`
entry is `0`.  ⇒ the record slice did NOT absorb the decoherence, and the `S` obligation retains
its content at `d = 1`. -/
theorem lookupS_recorded_fails_at_the_old_lowering :
    ¬ lookupS_recorded 1 demoTbl 5 demoEnv demoComOLD := by
  intro hS
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have e := hS 1 0 1 2 1 3 rfl lookupW_is_inhabited.1 (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [oldChannel_is_the_mixture] at e
  have hv : ∀ r : Nat,
      pureVec 5 (outVec demoTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ))
          (writeAddr (3 + 1) (2 ^ 1 - 1) r (fun _ => false)))
        = pureVec 5 (f_to_vec 5 (demoRec r 0) + f_to_vec 5 (demoRec r 1)) := by
    intro r
    congr 1
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoRec r k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  rw [show (2:Nat) ^ (2 ^ 1 - 1) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
    hv 0, hv 1] at e
  have hentry := congrFun (congrFun e (⟨2, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one, f_to_vec_apply,
    demoLoad_indices.1, demoLoad_indices.2, demoRec_indices.1, demoRec_indices.2.1,
    demoRec_indices.2.2.1, demoRec_indices.2.2.2] at hentry
  norm_num at hentry

/-! #### ⚠ AND IT IS NOT THE TABLE'S FAULT — the same refutation at a CONSTANT table -/

/-- `T[0] = T[1] = 1`: the loaded WORD does not depend on the address at all. -/
def constTbl : List Nat := [1, 1]

/-- ★ The constant table is `W`-admissible at the same layout, so the refutation below is not
reached through a refused configuration. -/
theorem constW_is_inhabited :
    LookupW constTbl 5 1 1 0 1 2 1 3 ∧ lookupW 1 constTbl 5 demoEnv :=
  have h : LookupW constTbl 5 1 1 0 1 2 1 3 :=
    LookupW.mk (by omega) (by omega) (by norm_num [constTbl])
      (by intro k hk; interval_cases k <;> norm_num [constTbl])
      (by omega) (by omega) (by omega) (by omega) (by norm_num)
  ⟨h, ⟨1, 0, 1, 2, 1, 3, rfl, h⟩⟩

/-- The constant table's prefix — the `k = 0` leaf now emits a `CX` too, and that is the only
difference from `demoPreOLD`. -/
def constPreOLD : Circ :=
  Circ.seq (Circ.X (GExpr.lit 3))
    (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
      (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
        (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
          (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
            (Circ.CX (GExpr.lit 3) (GExpr.lit 1))))))

noncomputable def constPreComOLD : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (Com.embedU (BaseUCom.CNOT 3 1))))))

noncomputable def constComOLD : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              -- ★ same restatement as `demoComOLD`: the first release node is now
              -- `Com.meas 1 (embedU (X 1)) cskip`, i.e. `resetCell 5 1`, not a bare collapse.
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)
                (Com.meas 1 (Com.embedU (BaseUCom.X 1)) Com.cskip)))))))

theorem constComOLD_is_the_lowering : lookupLowerOLD constTbl 5 1 1 0 1 2 1 3 = some constComOLD := rfl

theorem constPreComOLD_is_the_lowering :
    constPreOLD.toBaseCom (lookupAenv constTbl) 5 demoEnv 0 = some constPreComOLD := rfl

theorem constComOLD_splits (ρ : DensityMat 5) :
    c_eval constComOLD ρ = c_eval (mzChan 5 1) (c_eval constPreComOLD ρ) := rfl

/-- The constant-table prefix's channel, with its output label on the RHS — the `constTbl` twin of
`demoPreOLD_channel`, and the only `dSem` occurrence on this arm. -/
theorem constPreOLD_channel (f : Nat → Bool) :
    c_eval constPreComOLD (pureOf 5 f)
      = pureOf 5 (dSem (lookupAenv constTbl) 0 constPreOLD demoEnv f) := by
  obtain ⟨C, hC, hd⟩ :=
    dFrag_channel_dSem 5 (by norm_num) constPreOLD rfl (lookupAenv constTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCe : C = constPreComOLD := Option.some.inj (hC.symm.trans constPreComOLD_is_the_lowering)
  subst hCe
  exact hd f

/-- ⚠★ **THE RELEASE STILL READS THE ADDRESS** — with a constant table the WORD is address-blind and
the released ANCILLA is not, which is the whole point.  Stated on `c_eval`, as its demo twin. -/
theorem oldConstRelease_reads_the_address :
    (∃ φ : Nat → Bool, c_eval constPreComOLD (pureOf 5 (demoIn 0)) = pureOf 5 φ ∧ φ 1 = false)
      ∧ (∃ φ : Nat → Bool,
            c_eval constPreComOLD (pureOf 5 (demoIn 1)) = pureOf 5 φ ∧ φ 1 = true) :=
  ⟨⟨_, constPreOLD_channel (demoIn 0), rfl⟩, ⟨_, constPreOLD_channel (demoIn 1), rfl⟩⟩

theorem oldConstCross_block_dies (g h φg φh : Nat → Bool)
    (hg : c_eval constPreComOLD (pureOf 5 g) = pureOf 5 φg)
    (hh : c_eval constPreComOLD (pureOf 5 h) = pureOf 5 φh)
    (hne : φg 1 ≠ φh 1) :
    c_eval constComOLD (f_to_vec 5 g * (f_to_vec 5 h)ᴴ) = 0 := by
  rw [pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hg.symm.trans (constPreOLD_channel g)),
    pureOf_bit_eq (dim := 5) (w := 1) (by norm_num) (hh.symm.trans (constPreOLD_channel h))] at hne
  obtain ⟨Cp, ω, hCp, _hmod, hEq⟩ :=
    dRev_pair_channel 5 (by norm_num) constPreOLD rfl (lookupAenv constTbl) demoEnv 0
      (dSafe_of_dSafeB rfl)
  have hCpe : Cp = constPreComOLD := Option.some.inj (hCp.symm.trans constPreComOLD_is_the_lowering)
  subst hCpe
  show c_eval constComOLD (outerOf 5 g h) = 0
  rw [constComOLD_splits, hEq g h, c_eval_smul,
    mzChan_kills_disagreeing_blocks 5 1 (by norm_num) _ _ hne, smul_zero]

def constLoad (k : Nat) : Nat → Bool := loadAt constTbl 1 1 0 2 1 3 k (fun _ => false)

/-- ★ The two ideal outputs STILL differ — at the ADDRESS wire, not at the word wire.  MEASURED at
`dim = 5`: `6` and `22` (they were `3` and `11` at `dim = 4`). -/
theorem constLoad_indices :
    funbool_to_nat 5 (constLoad 0) = 6 ∧ funbool_to_nat 5 (constLoad 1) = 22 := ⟨rfl, rfl⟩

theorem oldConstChannel_is_the_mixture :
    c_eval constComOLD (pureVec 5 (inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)))
      = pureOf 5 (constLoad 0) + pureOf 5 (constLoad 1) := by
  obtain ⟨C, hC, hdiag⟩ :=
    dFrag_channel_dSem 5 (by norm_num) (lookupElabOLD constTbl 1 1 0 1 2 1 3) rfl
      (lookupAenv constTbl) demoEnv 0 (dSafe_of_dSafeB rfl)
  have hCe : C = constComOLD := Option.some.inj (hC.symm.trans constComOLD_is_the_lowering)
  subst hCe
  have hin : inVec 5 1 0 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (demoIn k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have hexp : pureVec 5 (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
      = (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ)
        + (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ
          + f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ) := by
    show (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))
        * (f_to_vec 5 (demoIn 0) + f_to_vec 5 (demoIn 1))ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have hd0 : c_eval constComOLD (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 0))ᴴ)
      = pureOf 5 (constLoad 0) := hdiag (demoIn 0)
  have hd1 : c_eval constComOLD (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 1))ᴴ)
      = pureOf 5 (constLoad 1) := hdiag (demoIn 1)
  obtain ⟨φ0, hφ0, hb0⟩ := oldConstRelease_reads_the_address.1
  obtain ⟨φ1, hφ1, hb1⟩ := oldConstRelease_reads_the_address.2
  have hc1 : c_eval constComOLD (f_to_vec 5 (demoIn 0) * (f_to_vec 5 (demoIn 1))ᴴ) = 0 :=
    oldConstCross_block_dies _ _ φ0 φ1 hφ0 hφ1 (by simp [hb0, hb1])
  have hc2 : c_eval constComOLD (f_to_vec 5 (demoIn 1) * (f_to_vec 5 (demoIn 0))ᴴ) = 0 :=
    oldConstCross_block_dies _ _ φ1 φ0 hφ1 hφ0 (by simp [hb0, hb1])
  rw [hin, hexp, c_eval_add, c_eval_add, c_eval_add, hd0, hd1, hc1, hc2, add_zero, zero_add]

/-- ⚠⚠★★★★★ **PROVED — `S` FAILS EVEN WHEN THE TABLE IS CONSTANT.**  `constTbl`'s two rows are
equal, so the loaded word carries NO address information; the read is still address-DEPENDENT
because the unary ancilla is, and it is the ancilla that is measured.

⇒ The defect is the Z-basis release, not the data — and `lookupNmoves`' address-dependence is not
what makes `S` fail. -/
theorem lookupS_fails_at_the_old_lowering_const :
    ¬ lookupS 1 constTbl 5 demoEnv constComOLD := by
  intro hS
  have hspec := hS 1 0 1 2 1 3 rfl constW_is_inhabited.1
  have hclean : cleanInput 1 1 3 (fun _ => false) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have hout : outVec constTbl 5 1 1 0 2 1 3 (fun _ => (1:ℂ)) (fun _ => false)
      = f_to_vec 5 (constLoad 0) + f_to_vec 5 (constLoad 1) := by
    show ∑ k ∈ Finset.range (2 ^ 1), (1:ℂ) • f_to_vec 5 (constLoad k) = _
    rw [show (2:Nat) ^ 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
      one_smul, one_smul]
  have e := hspec (fun _ => (1:ℂ)) (fun _ => false) hclean
  rw [oldConstChannel_is_the_mixture, hout] at e
  have hentry := congrFun (congrFun e (⟨6, by norm_num⟩ : Fin (2 ^ 5)))
    (⟨22, by norm_num⟩ : Fin (2 ^ 5))
  simp only [pureOf, pureVec, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, f_to_vec_apply, constLoad_indices.1, constLoad_indices.2] at hentry
  norm_num at hentry

/-- **PROVED — the OLD program fails `lookup_S_OLD` at the CONSTANT table too.** -/
theorem lookupOLD_S_false_at_a_constant_table : ¬ lookup_S_OLD 1 constTbl :=
  fun hS => lookupS_fails_at_the_old_lowering_const
    (hS 5 demoEnv constW_is_inhabited.2 constComOLD rfl)

end ReleaseControl

/-! ### §10a-ter. ⚠⚠⚠★★★★★★ THE REPAIR — AND WHAT THE 2026-08-18 RECORD-INDEX LOWERING DID TO IT

⚠⚠⚠ **THIS SECTION USED TO READ "THE REPAIR, PROVED — `lookupS` HOLDS OF THE SHIPPED PROGRAM AT THE
DEMO POINT", AND THAT CLAIM IS NOW FALSE.**  It is corrected here rather than deleted, and the two
theorems that carried it (`demoChannel_is_the_coherent_load`, `lookup_S_holds_at_demo`) are
WITHDRAWN with their reason stated in place, at §10a-ter-bis below.  Two independent things broke,
and neither is a proof-engineering accident:

**(1) THE RELEASE NOW LEAVES A RECEIPT, SO `lookupS`'S RANK-ONE EQUATION IS UNSATISFIABLE.**
`Circ.toBaseCom` used to DISCARD `Circ.measure`'s record index; `measure q s ⨾ cif s …` lowered to
a bare collapse of `q` followed by a re-measurement of `q`, and the composite differed from the
reference channel `MeasuredLookupUncompute.measBitUncompute` only by an idempotent extra collapse.
That is why `andRelease_c_equiv_measANDUncompute` could identify the release with
`MeasuredANDUncompute.measANDUncompute` up to `c_equiv`.  The lowering now honours the slot, so the
release is

    H q ⨾ meas q (X s) cskip ⨾ meas s (P ⨾ X q) cskip

— `measBitUncompute` **plus a recorded outcome on wire `s`**.  ⚠ `andRelease_c_equiv_measANDUncompute`
and `measStep_c_equiv_measBitUncompute(_of_equiv)` WERE DELETED UPSTREAM FOR CAUSE
(`GE2021/Unlookup/MeasuredRelease.lean`, §2's note): *"which differs in a way no `c_equiv` can
absorb: wire `s` is SET when the outcome is 1"*.  So step 3 of the old mechanism no longer exists.

⇒ AND THE CONSEQUENCE IS ABOUT THE SPEC, NOT ONLY ABOUT THE PROOF.  `Circ`'s record slots and its
qubit wires are ONE index space, so the receipt is a WIRE of the same register.  The output of the
release is therefore a **rank-two cq state**: two half-weight branches carrying the SAME data label
and differing exactly on `s`.  `RecordedRelease` says this in its own words (§5, on the shipped
`mxAtCell`): *"`c_eval` of a `Com.meas` returns the SUM of the two branches, so the output of §4 is
a rank-2 cq state.  A postcondition of the form `BranchOnRecord …` is therefore FALSE for every
`A`, `B` … The record-branch content is recovered by CONDITIONING on the record wire"*.
`lookupS` (§4) asks for `c_eval C ρ_in = pureVec (outVec …)`, a RANK-ONE density in which the record
wire reads `f`'s value.  No recording release can satisfy it.  The record-sliced reading that CAN be
satisfied is written down, as a spec and not as prose, at `lookupS_recorded` (§4-bis).

**(2) ⚠⚠ THIS REASON IS REPAIRED, 2026-08-19 — REASON (1) IS NOT.**  It read:
*"AT THE SHIPPED DEMO CONFIGURATION THE RECORD SLOT ALIASES THE ADDRESS BAND.  `lookupEnv` pins
`cb := 0` …, the gadget's top-level release records into `cb + 2^d − 2`, and at `d = 1` that is
slot `0` — which at the demo layout IS `addrBase`.  So at this point the release's recording `X`
flips the ADDRESS wire and its `cif` guard MEASURES the address … ⇒ Even the corrected
`lookupS_recorded` is FALSE here; a proof of it needs a layout whose record band is disjoint from
the qubit bands, which `LookupW` does not yet demand."*

Every clause of that was true, and none of it is any more.  The record base is the program's own
qubit width `ctrl + 1 = 4`; the recording `X` targets wire `4` and the guard measures wire `4`,
both above the qubit footprint `[0,3]`; `LookupW.hdim` now demands `ctrl + 2^d ≤ dim` and
`cleanInput` puts the band in `|0⟩`.  `demoRelease_records_into_a_private_slot` states the repaired
shape on the elaborate by `rfl`, and `LookupW_constrains_the_record_band` states the clause.
⇒ `lookupS_recorded` is no longer refuted at the demo point by a LAYOUT defect.  It is still
UNPROVED, and reason (1) is untouched: `lookupS` itself remains unsatisfiable by any recording
release, at every layout, and that is a fact about the spec.

## WHAT SURVIVES, AND IT IS MOST OF THE SECTION

Steps 1, 2, 4, 5 and 7 of the old mechanism are untouched and still proved:

1. `demoCom_is_the_lowering` (`rfl`) — the canonical path's own output.  Its last three nodes are
   `H 1`, `meas 1 (X 4) cskip` (the recording measurement) and
   `meas 4 (H 0 ; CNOT 3 0 ; H 0 ; X 1) cskip` (the guard, on the RECORD slot).  ⚠ Those two
   indices read `0` until 2026-08-19 — that was defect (2), and it is what moved.
2. `demo_release_is_measStep` (`rfl`) — that release IS
   `MeasuredRelease.measStep (lit 1) (lit 4) (czBody (lit 3) (lit 0))`, the term the frozen adapter
   column reasons about, RECORD SLOT INCLUDED.  ⚠ This is the anti-lookalike anchor: `⨾` is
   `infixr`, so the parenthesisation is load-bearing and `rfl` is what pins it.  It also pins the
   slot, which is how defect (2) became visible at all — and, now, how the repair is pinned.
   ⚠ `czBody`'s `lit 0` is `addrBase` and did NOT move; the old coincidence between it and
   `measStep`'s second argument WAS the aliasing.
4. `demoPrefix_transports_the_superposition` — the reversible prefix (`X 3`, `CCX 3 0 1`, the two
   leaves, the two `CNOT 3 1`) carries `Σ_k α_k |g_k⟩` to `Σ_k α_k |π g_k⟩` with **no phase at all**:
   each factor is `Com.embedU` of a PERMUTATION, so `f_to_vec_X_uc_eval` / `f_to_vec_CNOT_proved` /
   `f_to_vec_CCX_proved` apply branch by branch and `conj_outer_product` lifts to the density.
   ⚠ Deliberately NOT via `CircPairRail.dRev_superposition`: that theorem's per-branch coefficient
   is an existential unit phase `ω (F x)`, and a phase that differs between the two address branches
   would break exactly the equation being proved here.  The permutation route has coefficient `1` by
   construction.
5. `demoLab5_is_the_AND` — at the release the ancilla really does hold `ctrl ∧ addr` on every
   branch.  This is what makes the X-basis release LEGAL, and it is unchanged by the record: it is a
   statement about the prefix.
7. `demoLab5_released_is_the_load` — the released label is `loadAt`, §3's circuit-free ideal.

What is GONE is exactly step 3 (the deleted `c_equiv` bridge) and step 6
(`measANDUncompute_perfect`, which is about the un-recorded cell and no longer applies to the
shipped one).  ⇒ The open work is a from-scratch channel theorem for the RECORDED release; the
shipped template is `RecordedRelease.ff_mxAtCell_records_and_releases` (§4) and
`ff_mxAtCell_branchOnRecord` (§5), which do exactly this for the correction-free cell `X q`.
-/

section CoherentRelease

open FormalRV.Framework.BaseCom (c_equiv)
open FormalRV.Shor.MeasuredANDUncompute (conj_outer_product)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease (measStep czBody)

/-- ★ **THE SHIPPED LOWERING AT THE DEMO POINT.**  Compare `demoComOLD`: the last three nodes are
`H 1 ; meas 1 (X 4) cskip ; meas 4 (H 0 ; CNOT 3 0 ; H 0 ; X 1) cskip` where the old one had two
`resetCell`s on wire `1`.  Everything before the release is IDENTICAL — literally `demoPreComOLD`.

⚠⚠★★★★★★ **RESTATED TWICE, AND THE SECOND RESTATEMENT IS THE REPAIR.**

(2026-08-18) It first read `… ; H 1 ; BaseCom.measure 1 ; meas 1 (…) cskip` — a bare collapse of
wire `1` followed by a re-measurement of wire `1`, because `Circ.toBaseCom` discarded
`Circ.measure`'s record index.  The lowering honours it now.

(2026-08-18, second form) With `lookupEnv` pinning `cb := 0` the record slot was **wire `0`**, and
wire `0` is `addrBase` — so the release recorded into, and then measured, THE ADDRESS WIRE.  That
was the defect, and `demoRelease_records_into_the_address_band` stated it.

(2026-08-19, this form) The record base is no longer a free parameter: it is the program's own
qubit width `ctrl + 1 = 4`.  So

* the recording node is `Com.meas 1 (embedU (X 4)) cskip` — it flips **wire 4**, a private record
  slot, on outcome `1`;
* the guard node is `Com.meas 4 … cskip` — it measures **wire 4**;
* the correction body is UNCHANGED: `H 0 ; CNOT 3 0 ; H 0` is `czBody (lit 3) (lit 0)`, whose `0`
  is `addrBase` and always was.  The old coincidence between that `0` and the record index WAS the
  aliasing.

⇒ `demoRelease_records_into_a_private_slot` states the repaired shape from the elaborate. -/
noncomputable def demoCom : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.X 3))
    (Com.useq (Com.embedU (BaseUCom.CCX 3 0 1))
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
          (Com.useq (Com.useq Com.cskip Com.cskip)
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 1))
              (Com.useq (Com.embedU (BaseUCom.H 1))
                (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
                  (Com.meas 4
                    (Com.useq
                      (Com.useq (Com.embedU (BaseUCom.H 0))
                        (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
                      (Com.embedU (BaseUCom.X 1)))
                    Com.cskip))))))))

/-- **PROVED — `demoCom` IS THE CANONICAL PATH'S OWN OUTPUT.**  `rfl` on `elab → lower`. -/
theorem demoCom_is_the_lowering : lookupLower demoTbl 5 1 1 0 1 2 1 3 = some demoCom := rfl

/-- ⚠★★★★★ **PROVED — THE ANTI-LOOKALIKE ANCHOR.**  The elaborate's release is EXACTLY the term the
frozen adapter column reasons about, parentheses included.  `MeasuredRelease.lean` §4 records that
this is the check a previous lane got wrong. -/
theorem demo_release_is_measStep :
    lookupElab demoTbl 1 1 0 1 2 1 3
      = Circ.seq (Circ.X (GExpr.lit 3))
          (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
            (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
              (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                (Circ.seq (Circ.seq Circ.skip Circ.skip)
                  (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                    (measStep (GExpr.lit 1) (GExpr.lit 4)
                      (czBody (GExpr.lit 3) (GExpr.lit 0)))))))) := rfl

/-- The release cell, as a `BaseCom` subterm of `demoCom`. -/
noncomputable def demoRelease : BaseCom 5 :=
  Com.useq (Com.embedU (BaseUCom.H 1))
    (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
      (Com.meas 4
        (Com.useq
          (Com.useq (Com.embedU (BaseUCom.H 0))
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
          (Com.embedU (BaseUCom.X 1)))
        Com.cskip))

theorem demoRelease_is_the_lowering :
    (measStep (GExpr.lit 1) (GExpr.lit 4) (czBody (GExpr.lit 3) (GExpr.lit 0))).toBaseCom
      (lookupAenv demoTbl) 5 demoEnv 0 = some demoRelease := rfl

/-- ★★★★★★ **PROVED — AT THE SHIPPED DEMO CONFIGURATION THE RELEASE RECORDS INTO A PRIVATE SLOT,
ABOVE EVERY QUBIT BAND.**

⚠⚠⚠ **THIS THEOREM WAS `demoRelease_records_into_the_address_band`, AND IT IS NOT MERELY RENAMED —
IT IS REFUTED BY THE REPAIR.**  It read, and PROVED, this conjunction:

    lookupElab demoTbl 1 1 0 1 2 1 3 = … (measStep (lit 1) (lit 0) (czBody (lit 3) (lit 0))) …
      ∧ (0 ≤ 0 ∧ (0:Nat) < 0 + 1)                       -- slot `0` is in the address band [0,1)
      ∧ demoRelease = … (meas 1 (embedU (X 0))) ; (meas 0 …) …

Its second conjunct said the record slot lay INSIDE the address band, and its third exhibited the
lowered nodes that flipped and then measured wire `0` = `addrBase`.  Both are now FALSE: the record
base is `ctrl + 1 = 4` and `measStep`'s second argument is `GExpr.lit 4`.  The statement is
therefore replaced, in place, by the fact that the aliasing is GONE — same three-part shape, so the
two can be diffed:

* the elaborate's release names record slot `4` (`demo_release_is_measStep`, whose `measStep`'s
  second argument is `GExpr.lit 4`);
* `4` is ABOVE the whole qubit footprint `[0, ctrl] = [0, 3]` — that is the arithmetic conjunct,
  and it is what the old one denied;
* consequently the lowered recording node is `Com.meas 1 (embedU (X 4)) cskip` and the guard node
  is `Com.meas 4 … cskip`.  The correction body still names wire `0`, because that `0` is
  `addrBase` and always was.

⚠ It never WAS a defect of the gadget.  `unaryQROMSegCoh` records into `cb + 2^d − 2`, correct
relative to a record base that misses the qubit bands; the demo point used to inherit `cb = 0` from
`lookupEnv`, where it was pinned BECAUSE IT USED TO BE DEAD.  The repair was to the record-base
CONVENTION (`c[j]` is wire `qubits + j`), not to a frozen gadget — exactly as the old docstring
predicted. -/
theorem demoRelease_records_into_a_private_slot :
    lookupElab demoTbl 1 1 0 1 2 1 3
        = Circ.seq (Circ.X (GExpr.lit 3))
            (Circ.seq (Circ.CCX (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 1))
              (Circ.seq (Circ.seq Circ.skip (Circ.CX (GExpr.lit 1) (GExpr.lit 2)))
                (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                  (Circ.seq (Circ.seq Circ.skip Circ.skip)
                    (Circ.seq (Circ.CX (GExpr.lit 3) (GExpr.lit 1))
                      (measStep (GExpr.lit 1) (GExpr.lit 4)
                        (czBody (GExpr.lit 3) (GExpr.lit 0))))))))
      ∧ ¬ (0 ≤ 4 ∧ (4:Nat) < 0 + 1)
      ∧ (3 : Nat) < 4
      ∧ demoRelease
          = Com.useq (Com.embedU (BaseUCom.H 1))
              (Com.useq (Com.meas 1 (Com.embedU (BaseUCom.X 4)) Com.cskip)
                (Com.meas 4
                  (Com.useq
                    (Com.useq (Com.embedU (BaseUCom.H 0))
                      (Com.useq (Com.embedU (BaseUCom.CNOT 3 0)) (Com.embedU (BaseUCom.H 0))))
                    (Com.embedU (BaseUCom.X 1)))
                  Com.cskip)) :=
  ⟨demo_release_is_measStep, by omega, by omega, rfl⟩

/-- ★★★★★★ **PROVED — `LookupW` NOW CONSTRAINS THE RECORD BAND, AND THE GAP IS CLOSED.**

⚠⚠⚠ **THIS THEOREM WAS `LookupW_says_nothing_about_the_record_band`, AND IT ASSERTED A GAP.**  It
read, and PROVED,

    LookupW demoTbl 4 1 1 0 1 2 1 3
      ∧ Circ.measSlots (lookupElab demoTbl 1 1 0 1 2 1 3) demoEnv (lookupAenv demoTbl) = [0]
      ∧ (0 ≤ 0 ∧ (0:Nat) < 0 + 1)

— *"the demo configuration IS `LookupW`-well-formed and its record slot `0` IS inside the address
band, so the two are jointly satisfiable and the missing clause is real rather than
hypothetical"*.  Its docstring proposed a `posBase + posStride·W + 1 ≤ cb`-style disjointness
clause and deferred it, because `lookupW`/`cleanInput` are read by
`FormalRV/QParamSpec/LookupStructure.lean` too.

**ALL THREE CONJUNCTS ARE NOW FALSE, and each for a different reason** — which is why this is a
restatement and not a repoint:
1. `LookupW demoTbl 4 …` is false: `hdim` now demands `ctrl + 2^d = 3 + 2 ≤ dim`, so the demo
   width is `5`.
2. `measSlots … = [0]` is false: MEASURED, it is `[4]` — the record base is `ctrl + 1`.
3. `0 ≤ 0 ∧ 0 < 1` is still true of `0`, but `0` is no longer the slot.

What replaces it is the CLOSURE, in the same inhabitation shape: the demo point is admissible, its
record band is exactly the singleton `[4]`, that slot is above the qubit footprint, and `hdim`
is what forces the register to be wide enough to hold it.  ⚠ The disjointness the old docstring
asked for is now STRUCTURAL, not a hypothesis: the record base IS the qubit width, so no layout can
produce an overlap.  What `LookupW` still has to SAY is only that `dim` reaches the top of the
band — and that is `hdim`. -/
theorem LookupW_constrains_the_record_band :
    LookupW demoTbl 5 1 1 0 1 2 1 3
      ∧ Circ.measSlots (lookupElab demoTbl 1 1 0 1 2 1 3) demoEnv (lookupAenv demoTbl) = [4]
      ∧ ¬ (0 ≤ 4 ∧ (4:Nat) < 0 + 1)
      ∧ (∀ (tbl : List Nat) (dim d W ab nb pb ps ctrl : Nat),
          LookupW tbl dim d W ab nb pb ps ctrl → ctrl + 2 ^ d ≤ dim) :=
  ⟨lookupW_is_inhabited.1, rfl, by omega, fun _ _ _ _ _ _ _ _ _ h => h.hdim⟩

/-- **PROVED — THE SPLIT IS DEFINITIONAL**, and the prefix is the OLD one verbatim. -/
theorem demoCom_splits (ρ : DensityMat 5) :
    c_eval demoCom ρ = c_eval demoRelease (c_eval demoPreComOLD ρ) := rfl

/-! #### The six branch labels the reversible prefix walks through -/

/-- The input label on address branch `k`. -/
def demoLab0 (f : Nat → Bool) (k : Nat) : Nat → Bool := writeAddr 0 1 k f
/-- …after `X 3` (the program's `X(ctrl)`). -/
def demoLab1 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab0 f k) 3 (!(demoLab0 f k) 3)
/-- …after `CCX 3 0 1` (the unary node). -/
def demoLab2 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab1 f k) 1 (xor (demoLab1 f k 1) (demoLab1 f k 3 && demoLab1 f k 0))
/-- …after the `T[1] = 1` leaf's `CX 1 2`. -/
def demoLab3 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab2 f k) 2 (xor (demoLab2 f k 2) (demoLab2 f k 1))
/-- …after the first `CX 3 1`. -/
def demoLab4 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab3 f k) 1 (xor (demoLab3 f k 1) (demoLab3 f k 3))
/-- …after the second `CX 3 1` — the label the release sees. -/
def demoLab5 (f : Nat → Bool) (k : Nat) : Nat → Bool :=
  update (demoLab4 f k) 1 (xor (demoLab4 f k 1) (demoLab4 f k 3))

/-- The two-branch superposition carried by a label family. -/
noncomputable def demoVec (h : Nat → (Nat → Bool)) (α : Nat → ℂ) :
    Matrix (Fin (2 ^ 5)) (Fin 1) ℂ :=
  ∑ k ∈ Finset.range 2, α k • f_to_vec 5 (h k)

/-- A PERMUTATION moves every branch and touches no amplitude. -/
private theorem demoPush (U : BaseUCom 5) (h h' : Nat → (Nat → Bool)) (α : Nat → ℂ)
    (hU : ∀ k, uc_eval U * f_to_vec 5 (h k) = f_to_vec 5 (h' k)) :
    uc_eval U * demoVec h α = demoVec h' α := by
  show uc_eval U * (∑ k ∈ Finset.range 2, α k • f_to_vec 5 (h k)) = _
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.mul_smul, hU k])

/-- …and conjugation by it keeps the state PURE. -/
private theorem demoStepU (U : BaseUCom 5) (ψ ψ' : Matrix (Fin (2 ^ 5)) (Fin 1) ℂ)
    (h : uc_eval U * ψ = ψ') :
    c_eval (Com.embedU U) (ψ * ψᴴ) = ψ' * ψ'ᴴ := by
  show uc_eval U * (ψ * ψᴴ) * (uc_eval U)ᴴ = _
  rw [conj_outer_product, h]

/-- ★★★★★ **PROVED — THE REVERSIBLE PREFIX TRANSPORTS THE SUPERPOSITION, WITH ITS AMPLITUDES AND
WITHOUT A PHASE.**  ⚠ Not `dRev_superposition`: that gives an EXISTENTIAL per-branch unit phase
`ω (F x)`, and a phase differing between the two address branches would falsify the capstone.  Every
factor here is `embedU` of a permutation, so the coefficient is `1` by construction. -/
theorem demoPrefix_transports_the_superposition (α : Nat → ℂ) (f : Nat → Bool) :
    c_eval demoPreComOLD (demoVec (demoLab0 f) α * (demoVec (demoLab0 f) α)ᴴ)
      = demoVec (demoLab5 f) α * (demoVec (demoLab5 f) α)ᴴ := by
  have h1 : uc_eval (BaseUCom.X 3 : BaseUCom 5) * demoVec (demoLab0 f) α
      = demoVec (demoLab1 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_X_uc_eval 5 3 (by norm_num) _)
  have h2 : uc_eval (BaseUCom.CCX 3 0 1 : BaseUCom 5) * demoVec (demoLab1 f) α
      = demoVec (demoLab2 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CCX_proved 5 3 0 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _)
  have h3 : uc_eval (BaseUCom.CNOT 1 2 : BaseUCom 5) * demoVec (demoLab2 f) α
      = demoVec (demoLab3 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 1 2 _ (by norm_num) (by norm_num)
      (by norm_num))
  have h4 : uc_eval (BaseUCom.CNOT 3 1 : BaseUCom 5) * demoVec (demoLab3 f) α
      = demoVec (demoLab4 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 3 1 _ (by norm_num) (by norm_num)
      (by norm_num))
  have h5 : uc_eval (BaseUCom.CNOT 3 1 : BaseUCom 5) * demoVec (demoLab4 f) α
      = demoVec (demoLab5 f) α :=
    demoPush _ _ _ _ (fun k => f_to_vec_CNOT_proved 5 3 1 _ (by norm_num) (by norm_num)
      (by norm_num))
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.useq Com.cskip Com.cskip)
        (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
          (c_eval (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 2)))
            (c_eval (Com.embedU (BaseUCom.CCX 3 0 1))
              (c_eval (Com.embedU (BaseUCom.X 3))
                (demoVec (demoLab0 f) α * (demoVec (demoLab0 f) α)ᴴ)))))) = _
  rw [demoStepU _ _ _ h1, demoStepU _ _ _ h2]
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.useq Com.cskip Com.cskip)
        (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
          (c_eval (Com.embedU (BaseUCom.CNOT 1 2))
            (demoVec (demoLab2 f) α * (demoVec (demoLab2 f) α)ᴴ)))) = _
  rw [demoStepU _ _ _ h3]
  show c_eval (Com.embedU (BaseUCom.CNOT 3 1))
      (c_eval (Com.embedU (BaseUCom.CNOT 3 1))
        (demoVec (demoLab3 f) α * (demoVec (demoLab3 f) α)ᴴ)) = _
  rw [demoStepU _ _ _ h4, demoStepU _ _ _ h5]

/-- ★★ **PROVED — THE RELEASE IS LEGAL: the ancilla holds `ctrl ∧ addr` on EVERY branch.**  This was
`measANDUncompute_perfect`'s hypothesis, and it is the reason a Z-basis reset was tempting and
wrong: the wire is a genuine AND of two wires the state is superposed over.  ⚠ 2026-08-18: that
theorem is no longer applicable to the shipped release (§10a-ter (1)), but this statement is about
the PREFIX and is therefore untouched — it is the hypothesis any replacement channel theorem for the
recorded cell will need in exactly this form. -/
theorem demoLab5_is_the_AND (f : Nat → Bool) (hf1 : f 1 = false) (hf3 : f 3 = false) (k : Nat) :
    demoLab5 f k 1 = (demoLab5 f k 3 && demoLab5 f k 0) := by
  simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update, hf1, hf3]

/-- ★★ **PROVED — AND THE RELEASED LABEL IS §3's CIRCUIT-FREE IDEAL**, on both address branches:
address band still `k`, target band XORed with `T[k]`, ancilla back to `|0⟩`, held control `|1⟩`. -/
theorem demoLab5_released_is_the_load (f : Nat → Bool) (hf1 : f 1 = false) (hf3 : f 3 = false)
    (k : Nat) (hk : k < 2) :
    update (demoLab5 f k) 1 false = loadAt demoTbl 1 1 0 2 1 3 k f := by
  interval_cases k <;>
  · funext w
    match w with
    | 0 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 1 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 2 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | 3 => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]
    | (n+4) => simp [demoLab5, demoLab4, demoLab3, demoLab2, demoLab1, demoLab0, writeAddr, update,
             loadAt, setBit, xorWord, wordBitAt, posAt, demoTbl, hf1, hf3]

/-! #### ⚠⚠⚠ §10a-ter-bis. THE TWO WITHDRAWN CAPSTONES, AND WHAT REPLACES THEM

**`demoChannel_is_the_coherent_load : c_eval demoCom (pureVec 5 (inVec …)) = pureVec 5 (outVec …)`**
and **`lookup_S_holds_at_demo : lookupS 1 demoTbl 4 demoEnv demoCom`** STOOD HERE AND ARE WITHDRAWN
ON 2026-08-18.  They are not weakened, not renamed and not re-proved with a hypothesis added; they
are stated here, in full, as claims this file no longer makes, with the reason each fails:

* **Their proof no longer exists.**  It ran
  `demoCom_splits → demoPrefix_transports_the_superposition → demoRelease_c_equiv →
   measANDUncompute_perfect`, and its third step,
  `GE2021UnlookupMeasuredRelease.andRelease_c_equiv_measANDUncompute`, WAS DELETED UPSTREAM FOR
  CAUSE together with `measStep_c_equiv_measBitUncompute(_of_equiv)`.  The release is
  `measBitUncompute` PLUS a recorded outcome, and the deleting note says exactly why no `c_equiv`
  can absorb it: *"wire `s` is SET when the outcome is 1"*.

* **And the conclusion is FALSE, not merely unproved — twice over.**
  (i) `Circ` puts record slots and qubit wires in ONE index space, so the receipt is a wire of the
  same register: the release's output is a rank-two cq state (two half-weight branches on the same
  data label, differing exactly on the record wire), while `lookupS` demands the rank-one
  `pureVec (outVec …)` in which that wire reads `f`'s value.  `lookupS_recorded` (§4-bis) is the
  record-sliced reading that a recording release CAN satisfy.
  (ii) ⚠⚠ **THIS SECOND REASON IS RETIRED, 2026-08-19.**  It read: *"At THIS configuration the
  record slot is `0 = addrBase` (`demoRelease_records_into_the_address_band`,
  `LookupW_says_nothing_about_the_record_band`), so the recording `X` flips the ADDRESS and the
  guard MEASURES it — the same collapse §10a-bis refutes the superseded program for.  Even
  `lookupS_recorded` is false here."*  The record base is now the program's own qubit width
  `ctrl + 1 = 4`, above every qubit band; both cited theorems are refuted and replaced
  (`demoRelease_records_into_a_private_slot`, `LookupW_constrains_the_record_band`).
  ⇒ the two capstones stay WITHDRAWN on reason (i) ALONE, which is the structural one and the only
  one that was ever about the algorithm.

⇒ **WHAT THE FILE NOW CLAIMS ABOUT `S` AT THE DEMO POINT:** the refutation of the superseded program
(§10a-bis) stands unchanged and is proved; the SHIPPED program is refuted too, by
`LookupStructure.lookupS_fails_at_the_shipped_lowering` — on reason (i), the record, not on the
layout; the positive half does not exist.  `lookup_S_stands_open` below records that as a
theorem-shaped statement rather than as prose, so no reader can mistake the gap for an omission.

★ THE ROUTE BACK — **STEPS 1 AND 2 ARE TAKEN; 3 AND 4 ARE NOT.**
1. ✅ TAKEN 2026-08-19.  The record-band clause is in `LookupW` (`hdim : ctrl + 2^d ≤ dim`) and the
   record-clean clause is in `cleanInput` (third conjunct)
   (`RecordedRelease.ff_mxAtCell_records_and_releases`'s `hclear`/`hne`, both marked LOAD-BEARING).
   ⚠ `hne` is not a hypothesis here but STRUCTURAL: the record base IS the qubit width.
2. ✅ TAKEN 2026-08-19, but NOT the way this step proposed.  It said *"move the demo layout so
   `[cb, cb + 2^d − 1)` misses the qubit bands (`d = 1` needs one slot, so `addrBase = 1,
   ancBase = 2, posBase = 3, ctrl = 4, dim = 5` with `cb = 0` suffices)"* — i.e. push the QUBITS up
   and leave the records at `0`.  The convention that landed does the opposite and needs no layout
   choice at all: the records go ABOVE the qubits, at `ctrl + 1`.  The demo LAYOUT is unchanged
   (`addrBase = 0, ancBase = 1, posBase = 2, ctrl = 3`); only `dim` moved `4 → 5`, forced by `hdim`.
3. ⬜ OPEN.  Prove the recorded release's channel from scratch on the two-branch superposition,
   following `RecordedRelease` §3–§5 (`h_branch_density`, then `recSlice`), with
   `czBody_c_equiv_embedU_CZ` collapsing the `H ; CX ; H` correction to one `embedU (CZ 3 0)`.
   ★ The `d = 1` half of this now EXISTS as `LookupStructure.demoRelease_on_basis`, and it has the
   shape `ff_mxAtCell_records_and_releases` wants — the two branches share their data label and
   differ only on wire `4`.  What is missing is the SUPERPOSITION version and every `d ≥ 2`.
4. ⬜ OPEN.  Conclude `lookupS_recorded`, not `lookupS`.  ★ TAKEN as of 2026-08-20 for the SPEC
   half only: `lookupS_recorded` IS the `S` field now (§4-bis).  The PROOF half is untouched.

⚠⚠★★★★★★ **THE 2026-08-20 SEARCH FOR THE MISSING LEMMA, AND ITS RESULT — WRITTEN DOWN SO THE NEXT
HAND DOES NOT REPEAT IT.**  Two shipped columns come close and NEITHER reaches, for reasons that
are stated rather than guessed:

* `GE2021QROMCoherentReader.qromXCoh_channel_parametric` is EXACTLY the ∀-superposition strength
  step 3 wants — `∀ (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)`, ∀ depth, ∀ layout — and it
  is `#verify_clean`.  ⚠ BUT ITS CONCLUSION IS A UNITARY CONJUGATION,
  `c_eval C ρ = U ρ Uᴴ` with `U = uc_eval (unaryQROMPosRev …)`, i.e. RANK-PRESERVING.  That is the
  `lookupS` shape, and it is available there because `qromXCoh`'s release is
  `MeasuredRelease.measStep` at the ALIASED slot — it does NOT write a private record wire.
  `unaryQROMSegCoh` does (`measure (ancBase+d−1) (cb + 2^d − 2)`), and that one wire is the whole
  difference.  ⇒ importing it would prove a statement about a DIFFERENT circuit; pricing a
  modified circuit is the forbidden shortcut.
* `RecordFragment` HAS the record-aware fold — `dSemR` (a weighted `RDist` instead of `dSem`'s
  point map), `rMass`, `dFragR`/`dSafeR`/`dFragR_channel_dSemR`, covering 14 of 18 `Circ` arms.
  ⚠ BUT `Gidney2025Backbone`'s own header says the blocker in one line: *"EVERYTHING HERE IS
  DIAGONAL.  `pureOf → rMass` throughout … So `gOnePrimeOn_pair_channel` needs an OFF-DIAGONAL
  analogue of `rMass`."*  `lookupS_recorded`'s content IS the off-diagonal part (the cross-address
  coherences), so the diagonal fold cannot deliver it.  A second obligation is named there too:
  `dSafeR` AT THE REAL LAYOUT is unproved and does NOT transfer from `dSafe` (`dSafe` has no
  record band) — four wire conditions, two of them new.

⇒ **THE ONE MISSING OBJECT, NAMED: an off-diagonal (pair-strength) analogue of `RecordFragment`'s
`rMass`/`dSemR`, i.e. a `dFragR` fold that carries `outerOf g h` and not only `pureOf g`.**  With
it, step 3 is `demoRelease_on_basis` lifted by linearity and step 4 is a rewrite.  Without it the
`d = 1` demo instance is already out of reach, because the two address branches differ on the
ANCILLA wire the release measures — which is the cross-block case, not the diagonal one. -/

/-- ⚠★★★★★ **THE `S` COLUMN AT THE DEMO POINT, AS IT NOW STANDS: ONE PROVED REFUTATION AND NO
POSITIVE HALF.**

This replaces `the_release_is_exactly_what_S_separates`, whose second conjunct
(`lookupS 1 demoTbl 4 demoEnv demoCom`) is withdrawn above.  The first conjunct is unchanged and
still proved; the second conjunct here is the honest substitute — the two lowerings are DIFFERENT
objects, so the refutation of the old one is not automatically a statement about the new one.

⚠ Read what this does NOT say: it does not say the shipped program is wrong.  It says the file no
longer carries a proof that it is right, and §10a-ter-bis says why.

⚠⚠ **AND SINCE 2026-08-19 THE FILE CARRIES MORE THAN "OPEN" — THE NAME UNDERSTATES IT.**
`FormalRV/QParamSpec/LookupStructure.lean`'s `lookupS_fails_at_the_shipped_lowering` REFUTES
`lookupS 1 demoTbl 5 demoEnv demoCom` outright, and `lookupS_holds_is_refuted_at_demoTbl` reads
`¬ S_holds` off it.  The name is kept because the theorem below is unchanged and because the
refutation lives downstream; do not read "stands open" as "no verdict".  ⚠ The verdict is about
`lookupS`, the rank-one reading.

⚠⚠★ **AND ONE SENTENCE HERE WENT STALE ON 2026-08-20.**  It read: *"`lookupS_recorded` (§4-bis) is
neither proved nor refuted at any point."*  The second half is now FALSE —
`lookupS_recorded_fails_at_the_old_lowering` (§10a-bis) REFUTES it of the superseded lowering, and
that refutation is deliberate: it is the negative control that keeps the corrected `S` field from
being satisfiable for free.  ⚠ `lookupS_recorded` remains UNPROVED at every point, of the SHIPPED
lowering and in general.  The third conjunct below is that control, carried here so the two
readings' verdicts sit side by side. -/
theorem lookup_S_stands_open :
    ¬ lookupS 1 demoTbl 5 demoEnv demoComOLD ∧ demoCom ≠ demoComOLD
      ∧ ¬ lookupS_recorded 1 demoTbl 5 demoEnv demoComOLD :=
  ⟨lookupS_fails_at_the_old_lowering, by simp [demoCom, demoComOLD],
    lookupS_recorded_fails_at_the_old_lowering⟩

end CoherentRelease


/-! ### §10b. `#guard` — small scale, untrusted evaluator, NEVER the claim -/

-- ⚠⚠⚠★★★★★★ **THE RECORD BASE IS NOT A PARAMETER ANY MORE — AND BOTH OF THIS BLOCK'S PREVIOUS
-- FORMS ARE REFUTED.  READ THE HISTORY, IT IS THE POINT.**
--
-- FORM 1 (until 2026-08-17) asserted, and checked, that the elaborate is `cb`-INDEPENDENT:
--
--   #guard [0, 1, 7, 37].all (fun cb =>
--     lookupElabCb demoTbl 1 1 0 1 2 1 3 cb == lookupElabCb demoTbl 1 1 0 1 2 1 3 0 && …)
--
-- It PASSED, then FAILED, because `Circ.toBaseCom` began honouring `Circ.measure`'s record index
-- and `unaryQROMSegCoh` names a real slot `cb + 2^d − 2` in its `measure` and its `cif`.
--
-- FORM 2 (2026-08-17 to 2026-08-18) replaced it with the NEGATION, kept as a permanent control:
--
--   #guard lookupElabCb demoTbl 1 1 0 1 2 1 3 7 != lookupElabCb demoTbl 1 1 0 1 2 1 3 0
--   #guard lookupSlotsCb demoTbl 1 1 0 1 2 1 3 0 == [0]        -- …and five more like it
--
-- ⚠ **FORM 2 IS NOW FALSE, AND NOT BECAUSE THE SEMANTICS MOVED BACK.**  `cb` has LEFT the
-- program's parameter list: `FormalRV/Examples/Lookup/LookupLegacy.prog` passes the LITERAL `ctrl+1` (the
-- program's own declared qubit width, since slot `c[j]` IS wire `qubits + j`), and `lookupEnv`
-- dropped `("cb", 0)`.  So the environment's `"cb"` entry is now UNREAD, the two elaborates in
-- Form 2's first guard are EQUAL, and its slot guards name the wrong base.  ⇒ `cb`-blindness of
-- the ELABORATE is true again, for the opposite reason: not "the parameter never reaches a gate"
-- but "there is no such parameter".
--
-- ⚠⚠ **AND THE HAZARD THAT MAKES THIS BLOCK WORTH KEEPING IS THE SILENCE.**  `GExpr.eval`'s var
-- arm returns `0` for an UNBOUND name, so a stale `("cb", v)` binding and a missing one are
-- indistinguishable to the evaluator.  Nothing fails loudly except
-- `lookupProg_is_lookupProgOLD_with_the_coherent_release`'s `rfl`.  The first guard below is the
-- compiled statement of that blindness; the second is its ATTRIBUTABILITY control.
--
-- WHAT IS TRUE AND IS CHECKED HERE, all MEASURED at the new base:
--   * THE SPACE COLUMN.  `Circ.measSlots` (deliberately NOT deduplicated, so a double write would
--     be visible) is EXACTLY `[ctrl+1, ctrl+2, …, ctrl + 2^d − 1]` — `2^d − 1` slots, each written
--     ONCE.  That is the write-once discipline the lowering's arm depends on, and the reason
--     `unaryQROMSegCoh`'s second sub-call takes record base `cb + 2^(d−1) − 1`.  ⚠ THIS CLAIM IS
--     INHERITED, NOT NEW: Form 2 checked it at `d = 1,2,3` from two bases and it was independently
--     re-confirmed at `d = 4`.  Only the BASE moved, `cb ⟶ ctrl + 1`.
--   * THE BAND IS DISJOINT FROM THE QUBITS.  `Circ.qubitFootprint ∩ measSlots = []`, and the
--     footprint's maximum is `ctrl` — which is what makes `ctrl + 1` the right base and
--     `LookupW.hdim`'s `ctrl + 2^d ≤ dim` the right width.
--     ⚠ CONTRAST, MEASURED under the old pin: at `d = 4, ctrl = 12, cb = 0` the slots were
--     `[0 .. 14]` and the footprint `[0 .. 12]` — total overlap.
--   * THE COST COLUMN IS RECORD-BLIND, still.  `Circ.costN?` does not move with `ctrl`'s record
--     band; the eight `Circ.cost?` guards further down are the closed-form check.
private def lookupEnvCb (d W addrBase ancBase posBase posStride ctrl cb : Nat) : VarEnv :=
  [("d", d), ("W", W), ("addrBase", addrBase), ("ancBase", ancBase), ("posBase", posBase),
   ("posStride", posStride), ("ctrl", ctrl), ("cb", cb)]
private def lookupElabCb (tbl : List Nat) (d W ab nb pb ps c cb : Nat) : Circ :=
  elabAt lookupGenv (lookupAenv tbl) (6 * d + 10) (lookupEnvCb d W ab nb pb ps c cb) lookupProg
private def lookupSlots (tbl : List Nat) (d W ab nb pb ps c : Nat) : List Nat :=
  Circ.measSlots (lookupElab tbl d W ab nb pb ps c) (lookupEnv d W ab nb pb ps c) (lookupAenv tbl)
private def lookupFootprint (tbl : List Nat) (d W ab nb pb ps c : Nat) : List Nat :=
  Circ.qubitFootprint (lookupEnv d W ab nb pb ps c) (lookupAenv tbl)
    (lookupElab tbl d W ab nb pb ps c)
-- ★ THE ELABORATE IS BLIND TO A STALE `"cb"` BINDING — Form 2's first guard, NEGATED.
#guard lookupElabCb demoTbl 1 1 0 1 2 1 3 7 == lookupElabCb demoTbl 1 1 0 1 2 1 3 0
#guard lookupElabCb [0,1,2,3] 2 2 0 2 4 1 6 37 == lookupElabCb [0,1,2,3] 2 2 0 2 4 1 6 0
-- ⚠ ATTRIBUTABLE, and that is the half an equality guard usually omits: varying `ctrl` instead
-- DOES move the term, so the blindness above is a fact about `"cb"` and not about an evaluator
-- that ignores its environment.
#guard lookupElabCb demoTbl 1 1 0 1 2 1 3 0 != lookupElabCb demoTbl 1 1 0 1 2 1 4 0
-- ★ THE SPACE COLUMN, AT THE NEW BASE: exactly `2^d − 1` slots, contiguous from `ctrl + 1`,
-- no repeats, and MOVING WITH `ctrl` (two `ctrl`s per depth, so the base is pinned from both
-- sides rather than fitted at one point).
#guard lookupSlots demoTbl 1 1 0 1 2 1 3 == [4]
#guard lookupSlots demoTbl 1 1 0 1 2 1 9 == [10]
#guard lookupSlots [0,1,2,3] 2 2 0 2 4 1 6 == [7, 8, 9]
#guard lookupSlots [0,1,2,3] 2 2 0 2 4 1 11 == [12, 13, 14]
#guard lookupSlots [1,2,3,0,1,2,3,0] 3 2 0 3 6 1 9 == [10, 11, 12, 13, 14, 15, 16]
#guard lookupSlots [1,2,3,0,1,2,3,0] 3 2 0 3 6 1 11 == [12, 13, 14, 15, 16, 17, 18]
-- ★ …and the count is `2^d − 1` with no repeat, checked as such rather than read off the lists.
#guard [(1,1,0,1,2,1,3), (2,2,0,2,4,1,6), (3,2,0,3,6,1,9)].all (fun p =>
  let s := lookupSlots [1,2,3,0,1,2,3,0] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
             p.2.2.2.2.2.2
  s.length == 2 ^ p.1 - 1 && s.eraseDups.length == s.length)
-- ★★ THE RECORD BAND MISSES EVERY QUBIT BAND, and the footprint tops out at `ctrl`.
#guard [(1,1,0,1,2,1,3), (1,2,0,1,2,1,4), (2,2,0,2,4,1,6), (2,2,0,2,4,1,11), (3,2,0,3,6,1,9),
        (3,3,2,5,8,1,11)].all (fun p =>
  let e := lookupElab [1,2,3,0,1,2,3,0] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
             p.2.2.2.2.2.2
  let v := lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  let s := Circ.measSlots e v (lookupAenv [1,2,3,0,1,2,3,0])
  let q := Circ.qubitFootprint v (lookupAenv [1,2,3,0,1,2,3,0]) e
  q.all (fun w => !(s.contains w)) && q.all (fun w => w ≤ p.2.2.2.2.2.2))
-- ⚠ NOT FREE: the footprint is NON-EMPTY and does reach `ctrl`, so the bound above is tight and
-- not satisfied by refusal.
#guard (lookupFootprint [1,2,3,0,1,2,3,0] 2 2 0 2 4 1 6).contains 6

-- ★ THE FOOTPRINT'S MAXIMUM IS `ctrl`, PINNED FROM BOTH SIDES.  MEASURED (`Circ.qubitFootprint`,
-- the record-blind walk): `d=2 W=2 ab=0 nb=2 pb=4 ps=1 ctrl=6 ⟶ [0,1,2,3,4,5,6]`;
-- `d=3 W=3 ab=2 nb=5 pb=8 ps=1 ctrl=11 ⟶ [2,3,4,5,6,7,8,9,11]`;
-- `d=1 W=2 ab=0 nb=1 pb=2 ps=1 ctrl=4 ⟶ [0,1,2,3,4]`.  ⇒ qubit width `ctrl + 1`, which is what the
-- program declares and therefore what its record base is.

-- ★★ `lookupRdepth`'s NEW NON-VACUITY CONJUNCT, pinned from both sides (§11 item 7, closed).
-- The layering walk SUCCEEDS on the real elaborate at six points INCLUDING `d = 0`, which is the
-- point at which the old two-conjunct form was content-free (a refused walk and a real one both
-- report `(toffoliDepth, maxLayerWidth) = (0,0)` there).
#guard [(1,1,0,1,2,1,4), (1,2,0,1,2,1,5), (2,1,0,2,4,1,6), (2,2,0,2,4,1,7), (3,2,0,3,6,1,9),
        (0,2,0,0,0,1,3)].all (fun p =>
  (opSupports (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (lookupAenv [1,2,3,0,3,1,2,2]) 0 [] []
      (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2)).isSome)
-- ⚠ AND IT IS NOT FREE: the UNELABORATED program fails it, so the conjunct discriminates.
#guard !((opSupports (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2]) 0 [] []
  lookupProg).isSome)
-- ★ …and where the walk succeeds the other two conjuncts hold, at `d = 0,1,2,3`.
#guard [(1,1,0,1,2,1,4), (2,1,0,2,4,1,6), (3,2,0,3,6,1,9), (0,2,0,0,0,1,3)].all (fun p =>
  toffoliDepth (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (lookupAenv [1,2,3,0,3,1,2,2])
      (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2) == 2 ^ p.1 - 1
    && maxLayerWidth (lookupEnv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
        (lookupAenv [1,2,3,0,3,1,2,2])
        (lookupElab [1,2,3,0,3,1,2,2] p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2) ≤ 1)

-- ★ THE CLOSED FORM, PINNED ON THE REAL ELABORATE AT EIGHT POINTS:
--   `(d,W) ∈ {(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,2),(0,2)}`.
-- ⚠ This is NOT the `d = 0,1,2,3` × `W = 1,2,3` GRID the earlier comment claimed — `(0,1)`,
-- `(0,3)`, `(2,·)` at other layouts, `(3,1)` and `(3,3)` are NOT covered.  Corrected by adversarial
-- review 2026-08-14.  The table `[1,2,3,0,3,1,2,2]` has rows with 0, 1 and 2 set bits in the
-- window, so `tablePop` is exercised in every arm.
#guard Circ.cost? (lookupEnv 1 1 0 1 2 1 4) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 1 0 1 2 1 4) = some (lookupCost 1 1 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) = some (lookupCost 1 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 1 3 0 1 2 1 6) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 3 0 1 2 1 6) = some (lookupCost 1 3 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 1 0 2 4 1 6) = some (lookupCost 2 1 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = some (lookupCost 2 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 2 3 0 2 4 2 11) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 3 0 2 4 2 11) = some (lookupCost 2 3 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = some (lookupCost 3 2 [1,2,3,0,3,1,2,2])
#guard Circ.cost? (lookupEnv 0 2 0 0 0 1 3) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 0 2 0 0 0 1 3) = some (lookupCost 0 2 [1,2,3,0,3,1,2,2])

-- ★ AND THE SYMBOLIC RAIL AGREES WITH THE CLOSED FORM — `lookupRcount`'s own statement, at four
-- points.  This is the field the record actually carries (`R_holds`), and unlike Grover's and
-- Shor's it is SATISFIABLE.
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 1 0 2 4 1 6) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 2 1 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 3 7 30 40 4 99) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 2 3 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) (lookupRknown 3)
         (lookupRfuel 3) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 3 5 0 3 6 1 12) (lookupAenv [1,2,3,0,3,1,2,2]))
       = some (lookupCost 3 5 [1,2,3,0,3,1,2,2])
#guard (Circ.costSym (Circ.pevalAt lookupGenv (lookupAenv [7,0,0,5]) (lookupRknown 2)
         (lookupRfuel 2) lookupProg)).map
         (fun ce => ce.eval (lookupEnv 2 3 0 2 4 1 8) (lookupAenv [7,0,0,5]))
       = some (lookupCost 2 3 [7,0,0,5])

-- ★ THE DEPTH CLAIM, AT THREE WIDTHS: depth = Toffoli count, and no layer holds two gates.
#guard toffoliDepth (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) = 2 ^ 1 - 1
#guard maxLayerWidth (lookupEnv 1 2 0 1 2 1 5) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 1 2 0 1 2 1 5) ≤ 1
#guard toffoliDepth (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = 2 ^ 2 - 1
#guard maxLayerWidth (lookupEnv 2 2 0 2 4 1 7) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) ≤ 1
#guard toffoliDepth (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = 2 ^ 3 - 1
#guard maxLayerWidth (lookupEnv 3 2 0 3 6 1 9) (lookupAenv [1,2,3,0,3,1,2,2])
         (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) ≤ 1


-- ★ THE `isGround` HALF OF THE FUEL LAW — evaluator-checked at `d = 0, 1, 2, 3`.
--
-- ⚠⚠ **THE PROSE OF THIS BLOCK WAS STALE AND IS CORRECTED 2026-08-16.**  It described the
-- SUPERSEDED (Z-basis-release) program: *"MEASURED minimum ground fuel is d = 0 → 6, d = 1 → 12,
-- d = 2 → 19, d = 3 → 25, against `6d + 7`; so the law is LOOSE BY ONE at d ∈ {0,1}"*.  The guards
-- BELOW it had already been updated for the coherent release and the two disagreed.  The measured
-- minima of the SHIPPED program are
--
--        d = 0 → 6      d = 1 → 16      d = 2 → 22      d = 3 → 28
--
-- against `lookupFuel d = 6d + 10 = 10, 16, 22, 28`.  So the law is LOOSE at `d = 0` (where there
-- is no recursion at all) and EXACT at every `d ≥ 1` — the opposite of what the old text said, and
-- the reason `FormalRV/QParamSpec/LookupStructure.lean`'s induction only closes in its
-- extra-fuel-quantified form.  ★★ THESE GUARDS ARE NOW THE NEGATIVE HALF ONLY: the POSITIVE half
-- (`isGround` at `6d + 10`) is the THEOREM `LookupStructure.lookupElab_isGround`, ∀ `d`, ∀ `W`,
-- ∀ layout, ∀ table.  The `= false` guards below remain evaluation, not proof.
#guard FormalRV.QParam.isGround (lookupElab demoTbl 0 2 0 0 0 1 2) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 6
         (lookupEnv 0 2 0 0 0 1 2) lookupProg) = true      -- the measured minimum at d = 0
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 5
         (lookupEnv 0 2 0 0 0 1 2) lookupProg) = false     -- …and one below it

#guard FormalRV.QParam.isGround (lookupElab demoTbl 1 1 0 1 2 1 3) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 16
         (lookupEnv 1 1 0 1 2 1 3) lookupProg) = true      -- the measured minimum at d = 1
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv demoTbl) 15
         (lookupEnv 1 1 0 1 2 1 3) lookupProg) = false     -- …and one below it
#guard FormalRV.QParam.isGround (lookupElab [1,2,3,0,3,1,2,2] 2 2 0 2 4 1 7) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 22
         (lookupEnv 2 2 0 2 4 1 7) lookupProg) = true      -- the measured minimum at d = 2
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 21
         (lookupEnv 2 2 0 2 4 1 7) lookupProg) = false
#guard FormalRV.QParam.isGround (lookupElab [1,2,3,0,3,1,2,2] 3 2 0 3 6 1 9) = true
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 28
         (lookupEnv 3 2 0 3 6 1 9) lookupProg) = true      -- the measured minimum at d = 3
#guard FormalRV.QParam.isGround (Circ.instantiate lookupGenv (lookupAenv [1,2,3,0,3,1,2,2]) 27
         (lookupEnv 3 2 0 3 6 1 9) lookupProg) = false

-- ★ THE `d = 2` RELEASE SITES: three measurements, one per internal node, and the TOP one measures
-- `ancBase + 1`, written by a `CCX` controlled by `(ctrl, addrBase + 1)`.  The defect is not a
-- `d = 1` artifact.
#guard measuredWires (lookupElab [1,2,3,0] 2 2 0 2 4 1 6) = [2, 2, 3]
#guard ccxControlsOn 3 (lookupElab [1,2,3,0] 2 2 0 2 4 1 6) = [(6, 1)]

-- ★ THE TABLE CENSUS, PINNED.  `tablePop` is the only place `R` depends on the data, so a wrong
-- reading of it would silently shift every Clifford count.
#guard wordPop 2 3 = 2
#guard wordPop 2 5 = 1
#guard wordPop 1 2 = 0
#guard tablePop 2 2 [1,2,3,0] = 4
#guard tablePop 2 0 [1,2,3,0] = 0
#guard tablePop 1 1 [1,1] = 2

-- ★ THE IDEAL LOAD IS THE RIGHT FUNCTION, at the demo point: address 1, row `T[1] = 1`, so the
-- target wire 2 flips and the control wire 3 is left high.
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 2 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 0 (demoIn 0)) 2 = false
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 3 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 0 = true
#guard (loadAt demoTbl 1 1 0 2 1 3 1 (demoIn 1)) 1 = false

/-! ### §10c. VERIFIER GATE — every theorem this file STATES AS PROVED -/

#verify_clean FormalRV.Examples.Lookup.Spec.lookupProg_is_lookupProgOLD_with_the_coherent_release
#verify_clean FormalRV.Examples.Lookup.Spec.demoComOLD_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoPreComOLD_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoComOLD_splits
#verify_clean FormalRV.Examples.Lookup.Spec.pureOf_bit_eq
#verify_clean FormalRV.Examples.Lookup.Spec.demoPreOLD_channel
#verify_clean FormalRV.Examples.Lookup.Spec.constPreOLD_channel
#verify_clean FormalRV.Examples.Lookup.Spec.oldRelease_reads_the_address
#verify_clean FormalRV.Examples.Lookup.Spec.oldChannel_is_the_mixture
#verify_clean FormalRV.Examples.Lookup.Spec.lookupOLD_S_false_at_demo
#verify_clean FormalRV.Examples.Lookup.Spec.lookupOLD_S_false_at_a_constant_table
-- ★ THE NEGATIVE CONTROL FOR THE CORRECTED `S` FIELD — the corrected line is not satisfiable for
-- free: the superseded Z-basis release fails it at an INHABITED `W` point (`d = 1`).
#verify_clean FormalRV.Examples.Lookup.Spec.demoRec_zero_is_demoLoad
#verify_clean FormalRV.Examples.Lookup.Spec.demoRec_indices
#verify_clean FormalRV.Examples.Lookup.Spec.lookupS_recorded_fails_at_the_old_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.oldConstChannel_is_the_mixture
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demo_release_is_measStep
#verify_clean FormalRV.Examples.Lookup.Spec.demoRelease_is_the_lowering
#verify_clean FormalRV.Examples.Lookup.Spec.demoRelease_records_into_a_private_slot
#verify_clean FormalRV.Examples.Lookup.Spec.LookupW_constrains_the_record_band
#verify_clean FormalRV.Examples.Lookup.Spec.demoCom_splits
#verify_clean FormalRV.Examples.Lookup.Spec.demoPrefix_transports_the_superposition
#verify_clean FormalRV.Examples.Lookup.Spec.demoLab5_is_the_AND
#verify_clean FormalRV.Examples.Lookup.Spec.demoLab5_released_is_the_load
-- ⚠ `demoChannel_is_the_coherent_load`, `lookup_S_holds_at_demo` and
-- `the_release_is_exactly_what_S_separates` STOOD HERE.  All three are WITHDRAWN on 2026-08-18 —
-- see §10a-ter-bis for the statements and the two independent reasons each is false.
-- `lookup_S_stands_open` is what this file now claims in their place.
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_S_stands_open
#verify_clean FormalRV.Examples.Lookup.Spec.pureVec_is_pureOf
#verify_clean FormalRV.Examples.Lookup.Spec.lookupProg_is_not_comReady
#verify_clean FormalRV.Examples.Lookup.Spec.lookupW_is_inhabited
#verify_clean FormalRV.Examples.Lookup.Spec.lookupW_refusals_are_attributable
#verify_clean FormalRV.Examples.Lookup.Spec.lookupCost_sees_the_table
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_N_refuted
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_N_iff_moves
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_release_measures_the_address
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_loopsLive_is_vacuous
#verify_clean FormalRV.Examples.Lookup.Spec.d_zero_is_a_real_degeneracy
#verify_clean FormalRV.Examples.Lookup.Spec.W_zero_is_table_blind
#verify_clean FormalRV.Examples.Lookup.Spec.short_table_is_indistinguishable
#verify_clean FormalRV.Examples.Lookup.Spec.overwide_word_is_indistinguishable
#verify_clean FormalRV.Examples.Lookup.Spec.stride_zero_collides
#verify_clean FormalRV.Examples.Lookup.Spec.lookup_fuel_threshold
#verify_clean FormalRV.Examples.Lookup.Spec.rknown_must_carry_d
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_prog
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_aenv
#verify_clean FormalRV.Examples.Lookup.Spec.lookupSpec_S_on_the_circuit

end FormalRV.Examples.Lookup.Spec

/-! ## §11. ⚠ THE RESIDUAL LEDGER — what a reviewer must not assume is done

1. ★★★★★ **CLOSED-AND-REOPENED-SMALLER 2026-08-16 — `S` IS NO LONGER REFUTED; IT IS UNPROVED IN
   GENERAL AND PROVED AT THE DEMO POINT.**  This item used to read *"`S` IS EXPECTED FALSE, AND THE
   FIX IS TO THE PROGRAM, NOT TO THIS FILE … repointing the call is an edit to
   `FormalRV/QParamSpec/Programs.lean`, which is not this lane's file; it is recorded rather than taken."*  The
   repair has now been taken, in `Exercise/programs/Lookup.qprog` (the program's SOURCE since
   `qprog_def`): `unaryQROM` ⟶ `unaryQROMCoh`.  ⚠ Its two predictions were both right — the
   Clifford tally moved `3 → 7` per node — and one thing it did NOT predict also moved: the fuel,
   `6d + 7 → 6d + 10`.
   ⚠ **WHAT IS STILL OWED IS THE ∀ QUANTIFIERS, AND THEY ARE THE HARD PART.**
   this used to say *"`lookup_S_holds_at_demo` is `d = 1`, `tbl = demoTbl`, `dim = 4`, one layout —
   ∀ `α` and ∀ clean `f`, but ONE configuration"*.  Since 2026-08-18 not even that one configuration
   is proved (§10a-ter-bis).  It then said *"two well-formedness clauses are owed BEFORE the ∀s can
   be attacked: the record band must be disjoint from the qubit bands and must start clean"*.
   ✅ **BOTH LANDED 2026-08-19** — `LookupW.hdim : ctrl + 2^d ≤ dim` and `cleanInput`'s third
   conjunct, with disjointness made STRUCTURAL by the record-base convention rather than
   hypothesised.  ⚠⚠ AND THAT DID NOT MOVE THIS ITEM: `lookupS` is refuted at the demo point EITHER
   WAY (`LookupStructure.lookupS_fails_at_the_shipped_lowering`), now on the structural reason — a
   RECORDING release cannot meet a rank-one postcondition — which no layout clause can repair.  The
   target for a positive result is `lookupS_recorded`, and it is untouched.
   `LookupObligations.S_holds` needs ∀ `dim`, ∀ layout, ∀ `W` and (via the family) ∀ `d`.  The obstruction is residual (a): `Circ.instantiate` cannot unroll
   `unaryQROMSegCoh` at symbolic `d`, and unrolls the leaf `forRange "j" 0 W` only at concrete `W`,
   so there is no term for an induction to consume.
   ★ **AND THE MATHEMATICS FOR THE GENERAL CASE ALREADY EXISTS, ON ANOTHER RAIL.**
   `FormalRV/Shor/ProgramAdapters/GE2021/QROM/CoherentReader.qromXCoh_channel_parametric` is a
   ∀-depth, ∀-layout, ∀-superposition channel theorem for THIS gadget (`unaryQROMCoh_is_library`
   anchors the flat specialisation by `rfl`).  What is missing is the bridge from `elabAt`'s output
   to the adapter's `qromXCoh` recursion — a statement about the ELABORATOR, not about quantum
   mechanics.  That is the next lane, and it is a different kind of work from anything in this file.
   ⚠⚠⚠★★★★★★ **AND THAT SENTENCE IS TOO OPTIMISTIC — CORRECTED 2026-08-20 AFTER ACTUALLY READING
   THE THEOREM.**  `qromXCoh_channel_parametric`'s conclusion is `c_eval C ρ = U ρ Uᴴ`, a UNITARY
   CONJUGATION.  That is the `lookupS` shape — RANK-PRESERVING — and it is available there because
   `qromXCoh`'s release is `measStep` at the ALIASED slot: it does not write a private record wire.
   `unaryQROMSegCoh` does (`measure (ancBase+d−1) (cb + 2^d − 2)`), and that one wire is the entire
   difference between the two readings.  ⇒ the bridge is NOT only an elaborator statement: the
   adapter theorem, imported as-is, would prove something about a circuit the program does not
   contain.  The missing OBJECT is named at the end of §10a-ter-bis — an off-diagonal analogue of
   `RecordFragment.rMass`/`dSemR` — and `Gidney2025Backbone`'s header names the same gap
   independently.
   ⚠⚠ AND IT MUST NOT BE CLOSED BY WEAKENING `lookupS` TO `lookup_S_classical` — that is the
   substitution `SPEC_NORM.md` rule 8 forbids, and it is exactly the substitution that would have
   made the OLD circuit look correct.

2. **`GadgetSpec.loopsLive` IS VACUOUS AT BOTH LEVELS** (residual (b)) — third instance of
   `SPECS.md` (D3).  ⚠ REVISED 2026-08-14: the ELABORATE-level vacuity is UNIVERSAL, because
   `Circ.instantiate` unrolls every loop, so `Norm.lean:154` can never fail for ANY lane.  Moving
   the field onto `prog` is therefore the necessary half of the repair, and flipping `loopsRun`'s
   `.call` arm to `false` is what would then make it bite for `lookup`; both are edits to files
   this lane may not touch.

3. ★★★★★★ **CLOSED 2026-08-20 — `R` *IS* ∀-PARAMETRIC IN `d`.**  This item read: *"`R` IS NOT
   ∀-PARAMETRIC IN `d` (residual (a)).  `lookup_R_count_at_every_d` states the family reading;
   nothing proves it.  A structural fix would be a `Circ` node for bounded recursion, which
   `costSymN` could sum over the way it sums over `forRange`."*
   `FormalRV/QParamSpec/LookupResource.lean` proves `lookup_R_count_holds : ∀ d tbl, lookup_R_count d tbl`
   and `lookup_R_count_at_every_d_holds`, and **the prescribed structural fix was not needed**: no
   new `Circ` node, no change to `costSymN`, no second cost model.  What was actually missing was a
   convergence algebra for `Circ.pevalAt` (`Reach` / `ConvC`) — `pevalAt` is a whole-tree fixpoint
   loop with an EARLY STOP, so it does not distribute over `⨾` unless the finished side is a
   `peval1` fixpoint — plus one induction on the `unaryQROMSegCoh` recursion (`seg_ConvC`, the `R`-rail
   sibling of `LookupStructure.segCall_OKb`).  ⚠ The reason it was not an `rfl` like DJ's, Grover's
   and MeasAdder's stands unchanged and is worth keeping: those three call NON-recursive gadgets, so
   there is one literal `ce`; here the term is a tree of depth `d` with `2^d` leaves.

4. ★★ **CLOSED 2026-08-15 — THE FILE BUILDS.**  `lake build Exercise` is EXIT=0 and this file
   contributes 41 `#verify_clean` ACCEPTs (measured 2026-08-18; the note said 19).  This item used to read "THE FILE DOES NOT CURRENTLY
   BUILD": the `Circ.call` placement refactor (`(place : MapExpr)`) had left `CostSym.lean`,
   `FormalRV/QParam/Elab.lean`, `Layering.lean`, `GateLangLower.lean` and
   `Contract/Instances/CircSyntax.lean` unmigrated, so every "compiles today", every
   `#verify_clean` ACCEPT and every `#guard` in this file was UNVERIFIED.  That lane has landed and
   they have all now been run.  ⚠ Keep the shape of this item in mind rather than deleting it: the
   file was right to say so, and the same class of note in `FormalRV/QParamSpec/MeasAdder.lean` turned out
   to be hiding three wrong numbers behind it.

5. ⚠⚠ **REVISED AGAIN 2026-08-18 — THE SEMANTIC THEOREMS THIS ITEM POINTED AT ARE ABOUT THE
   SUPERSEDED PROGRAM ONLY.**  The item first read *"NOTHING ABOUT THE PROGRAM IS PROVED HERE …
   nothing about the program's SEMANTICS is proved"*, then (2026-08-16) claimed
   `demoChannel_is_the_coherent_load` / `lookup_S_holds_at_demo` /
   `the_release_is_exactly_what_S_separates` as semantic theorems about the SHIPPED lowering.  All
   three are withdrawn (§10a-ter-bis).  What remains semantic and proved is §10a-bis about the
   SUPERSEDED lowering (`oldChannel_is_the_mixture`, `lookupOLD_S_false_at_demo`), plus
   §10a-ter's structural facts about the shipped one (`demoCom_is_the_lowering`,
   `demo_release_is_measStep`, `demoRelease_records_into_a_private_slot`,
   `demoPrefix_transports_the_superposition`).
   ⚠⚠ **REVISED ONCE MORE 2026-08-19, AND THE LEDGER MOVED IN BOTH DIRECTIONS.**  GAINED: the
   shipped lowering's own channel at the demo point is now computed
   (`LookupStructure.demoRelease_on_basis`, `demoCom_on_branch`), and `lookupS` is REFUTED of it
   (`lookupS_fails_at_the_shipped_lowering`) on the structural reason rather than on a layout
   defect.  LOST: `LookupStructure.lookup_A_fails_at_demo` and its two supports
   (`demoRelease_leaves_the_ancilla_dirty`, `demoCom_ancilla_false_slice_is_zero`) are WITHDRAWN and
   REFUTED — the ancilla is clean now — so `A` at the demo point went from REFUTED to OPEN.  That is
   a proved result removed, and no substitute is claimed.
   ⚠ Keep the shape of the old item: the OTHER declarations are still controls on the STATEMENTS
   (fuel, cost census, traps, degeneracies, refusals), and `lookupSpec_prog`, `lookupSpec_aenv` and
   `lookupSpec_S_on_the_circuit` are still conditionals on the un-inhabited `LookupObligations` and
   are NOT evidence.  ⚠ And "proved here" means AT ONE CONFIGURATION — item 1.

6. ⚠ **`lookupRdepth` IS ON `elabAt`, NOT ON `pevalAt`** — half of the `R` column is on the
   correctness path's entry point, contrary to `SPEC_NORM.md` and to `Norm.lean:38`.  Structural:
   `Layering.opSupports` has no symbolic form.  Repointing it at `Circ.pevalAt` is the candidate
   repair and is UNVERIFIED (see item 4 — nothing can be verified right now).

7. ★★ **CLOSED 2026-08-15 — `lookupRdepth` NOW CARRIES THE NON-VACUITY CONJUNCT.**  It used to be
   content-free at `d = 0`: `Layering.supportsOf` swallows a failed walk with `.getD []`, so
   `(toffoliDepth, maxLayerWidth) = (0, 0)` was both the true answer at `d = 0` and the failure mode,
   and `lookupRdepth` carries no `LookupW` to exclude that point the way `LookupW.hd` does on the
   `S`/`A` path.  ⇒ `(opSupports … ).isSome = true` is now the FIRST conjunct, the same spelling
   Grover's `groverRdepth` and MeasAdder's `measAdder_R_depth` use — **one non-vacuity guard across
   three exercises, not three.**  §10b pins it from both sides (succeeds on the elaborate at six
   points including `d = 0`; refused on the unelaborated program).
   ⚠ This STRENGTHENED the obligation rather than repairing a proof, which is the only permitted
   direction; `R_depth_holds` now owes strictly more.

8. ★★★ **CLOSED OUTRIGHT 2026-08-16 — `N` IS DONE, AND THE FIELD COUNT HERE WAS WRONG.**
   `lookup_N_refuted` (§8) proves `¬ lookupNfalse`; `lookup_N_iff_moves` reduced what remained to
   `lookupNmoves`; and `LookupStructure.lookup_N_moves_holds` now proves THAT, so
   `lookup_N_holds : lookup_N` is a theorem.  ⚠ TWO corrections to the old wording of this item:
   `LookupObligations` has **SEVEN** fields, not the "EIGHT" it claimed (the deletion was right, the
   arithmetic was not); and `N` is no longer "half-closed" — it is CLOSED.  ⚠ And read the closure
   narrowly: `lookupNmoves` is a CLOSED proposition naming `demoTbl`, `dim = 5` (`dim = 4` before
   `hdim` was strengthened) and ONE layout, so
   discharging it settles the field at every `(d, tbl)` because of how the field is STATED, not
   because anything general about the program was proved.

9. ⚠ **`N` HAS NO NEGATIVE CONTROL ON THE `S` LINE.**  All five `lookupNfalse` disjuncts test
   `comReady`, three `W` clauses and the cost's table-sensitivity.  NOTHING in `N` fires if a later
   hand swaps `lookupS` for `lookup_S_classical` — the exact substitution the header calls out as
   the one to prevent (rule 8).  The protection is prose only.  A checkable disjunct would need a
   channel-level separation of the coherent and per-address readings, which is a proof, not a
   statement.

10. ★★★★★★ **CLOSED AGAIN 2026-08-19 — BY DELETING THE PARAMETER, WHICH IS THE OPPOSITE OF WHAT
    THIS ITEM PRESCRIBED.**

    ⚠ READ THE TWO SUPERSEDED FORMS, because the second one gave the WRONG REPAIR and a later hand
    would otherwise take it.
    * (2026-08-15) *"CLOSED — `cb` IS NOW PINNED DEAD, NOT ASSERTED DEAD.  §10b's first two guards:
      the ground elaborate is the SAME TERM at `cb ∈ {0, 1, 7, 37}` … the justification for that
      being harmless is compiled rather than argued."*
    * (2026-08-18) *"REOPENED … That guard now FAILS: `Circ.toBaseCom` honours `Circ.measure`'s
      record index, `unaryQROMSegCoh` names slot `cb + 2^d − 2`, and the elaborate at `cb = 7`
      DIFFERS from the one at `cb = 0`.  ⇒ `cb` is LIVE in the SPACE column … ⚠ AND THE PIN IS NOW
      A DEFECT, NOT A CONVENIENCE.  `lookupEnv`'s `"cb" ↦ 0` places the record band at
      `[0, 2^d − 1)`, which overlaps the ADDRESS band at every layout with `addrBase = 0` …
      **The repair is a NINTH PARAMETER on `lookupEnv`** plus a record-band clause on `LookupW`."*

    ⚠⚠ **THE DIAGNOSIS WAS RIGHT AND THE PRESCRIPTION WAS BACKWARDS.**  A ninth parameter would
    have made the record base a free choice that every caller and every proof has to carry, and
    nothing would have stopped the next hand from choosing `0` again.  The convention that landed
    removes the choice: a program's slot `c[j]` IS record wire `qubits + j`, so the base a program
    hands its callee is its OWN declared `q:` width.  `FormalRV/Examples/Lookup/LookupLegacy.prog` declares
    `program[q: ctrl + 1, c: 2^d - 1]` and passes the literal `ctrl+1`; `lookupEnv` went from EIGHT
    bindings to **SEVEN**, not to nine.

    ★ WHAT IS TRUE NOW, all re-measured at the new base (§10b):
    * `Circ.measSlots` of the elaborate is `[ctrl+1, …, ctrl + 2^d − 1]` — `2^d − 1` slots,
      contiguous, each written ONCE.  ⚠ The SHAPE of this claim is INHERITED from the 2026-08-18
      form and was independently re-confirmed; only the BASE moved.
    * the band is DISJOINT from `Circ.qubitFootprint`, whose maximum is `ctrl`, so `ctrl + 1` is
      forced rather than chosen;
    * `LookupW.hdim` was STRENGTHENED to `ctrl + 2^d ≤ dim` and `cleanInput` gained a record-clean
      clause — the two clauses this item asked for, and the reason the demo column moved `dim 4 → 5`
      and `lookupNfalse`'s refused configurations `dim 8 → 10`;
    * the ELABORATE is now blind to a stale `"cb"` binding again — for the opposite reason to 2015's
      "it never reaches a gate": THERE IS NO SUCH PARAMETER.  §10b checks that and its
      attributability control (varying `ctrl` DOES move the term).

    ⚠⚠ **AND THE SILENT-FAILURE HAZARD IS PERMANENT, SO IT IS RECORDED RATHER THAN CLOSED.**
    `GExpr.eval`'s var arm returns `0` for an unbound name (`GateLang.lean:79`).  A stale binding
    and a missing one are indistinguishable to the evaluator; if `LookupLegacy.prog` and this file ever
    disagree about the record base, the ONLY loud failure is
    `lookupProg_is_lookupProgOLD_with_the_coherent_release`'s `rfl`.  Do not delete that theorem.

11. ★★★★★ **NEW, 2026-08-16 — THE SYNTACTIC HALF OF THE RECURSION IS NOW AN INDUCTION.**
    `FormalRV/QParamSpec/LookupStructure.lean`'s `segCall_OKb` is an induction on `d` over
    `unaryQROMSegCoh`'s own `Circ.call` recursion, proving `isGround && comReady && ctrlFree` of the
    elaborate at EVERY `d`, `W`, layout and table.  ⚠ **THIS DOES NOT WEAKEN ITEM 1, AND MUST NOT BE
    READ AS PROGRESS ON IT.**  Item 1's obstruction is SEMANTIC: at `d ≥ 2` the release cells are
    INTERLEAVED with the reversible blocks, so §10a-ter's `prefix ; release` split does not exist and
    the `dFrag` fold rule `CircPairRail` lacks is still what is missing.  What item 11 shows is only
    that the recursion is not, by itself, an obstacle to a ∀-`d` argument — the SHAPE of the
    induction exists, and it carried `lowers`, `loopsLive` and (via `S`) `A`.
    ⚠ The fuel law is TIGHT, not generous: §10b's measured minima `16, 22, 28` at `d = 1,2,3` are
    exactly `6d + 10`, so the induction only closes in its extra-fuel-quantified form.

★ **FIVE CLOSED OUTRIGHT (4, 7, 8, 10, 11); ONE REPAIRED AND RE-SCOPED (1); ONE REVISED (5); FOUR
OPEN (2, 3, 6, 9).**  ⚠ Read item 1 carefully rather than as a tick: the ALIASING defect is gone,
and that was the thing no amount of ledger hygiene could touch — but the OBLIGATION is not
discharged.  `lookupS` is still REFUTED at the demo point, now for the structural reason (a
recording release cannot meet a rank-one postcondition), and the positive target is
`lookupS_recorded`, which is unproved at every point.  Those are different entries and conflating
them would be the exact overclaim this file audits elsewhere.

⚠⚠★★★★★★ **AND ON 2026-08-20 THE RECORD STOPPED CARRYING THE REFUTED ONE.**  Until then item 1's
obligation was `lookupS` IN THE `S` FIELD, i.e. the ledger was tracking a clause that is false —
so items 4, 7, 8, 10, 11 were "closed" around a spec under which every `S`-conditioned consequence
(notably `A_holds`) was vacuous.  The field is `lookupS_recorded` now.  ⚠ The ledger arithmetic
does NOT move: item 1 stays OPEN, nothing became proved, and the ONE thing that changed is that
the open entry is now a TRUE-OR-FALSE question about the program instead of a settled `False`.
The precise missing object is named at the end of §10a-ter-bis (an off-diagonal analogue of
`RecordFragment.rMass`); it is not a proof-engineering gap.

⚠⚠ **AND THE 2026-08-19 LANE COST THE FILE A PROVED RESULT.  SAY IT IN THE SUMMARY, NOT ONLY IN
ITEM 5.**  `LookupStructure.lookup_A_fails_at_demo` — `A` REFUTED at the demo point — is WITHDRAWN,
because its two supports are themselves refuted by the repair (the ancilla comes back CLEAN now).
`A` there is OPEN, not proved.  A repair that removes a refutation is still a repair, but the
ledger has to show the debit.

★ Note the THREE KINDS of closure, because they are not interchangeable.  Item 4 was closed by
MEASUREMENT (the build runs; the guard runs).  Items 7 and 8 were closed by PROOF, and in opposite
directions — 8 by discharging an obligation the record should never have carried, 7 by STRENGTHENING
one that was too weak to have content.  Item 10 was closed by DELETING THE DEGREE OF FREEDOM — the
parameter it was about no longer exists — which is the only kind that cannot regress, and it is the
kind its own prescription would have missed.  A ledger that only ever shrinks is not being
audited. -/
