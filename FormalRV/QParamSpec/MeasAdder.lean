/-
  FormalRV.QParamSpec.MeasAdder — **`FormalRV/QParamSpec/SPECS.md` §3, AS AN OBJECT A PROOF CAN DISCHARGE.**
  ════════════════════════════════════════════════════════════════════════════════════════
  The five prose lines of §3 become the five FIELDS of `FormalRV.QParamSpec.GadgetSpec`
  (`FormalRV/QParamSpec/Norm.lean:119`), so a missing line is a TYPE ERROR rather than a silence.

  THE PROGRAM: `FormalRV.QParamSpec.Programs.measAdder = call "gidneyAddMeasured" [n, 3·n]`
  (`FormalRV/QParamSpec/Programs.lean:73`), resolving in `GidneyPrograms.gidneyGadgets` to
  `gidneyForward ⨾ finalCxCascade ⨾ gidneyMeasReverse` (`GidneyPrograms.lean:269`).
  Interleaved layout, base 0: `read i = 3i`, `target i = 3i+1`, `carry i = 3i+2` — the repo's
  own `read_idx`/`target_idx`/`carry_idx` (`RippleCarryAdderDef.lean:40/43/46`), REUSED, not restated.

  **Paper.**  Gidney, *Halving the cost of quantum addition*, arXiv:1709.06648 (the measured
  temporary-AND release); GE2021 `main.tex:595` (measurement-based uncomputation).  ⚠ In BOTH the
  release is X-basis with a phase fixup and the shipped program's is not — see the next section.
  (`SPEC_NORM.md`'s format has a `Paper.` line and `GadgetSpec` has no field for it; it is carried
  here, in the one place a reader of this spec will look.  Reported upstream as a record gap.)

  ## ⚠★★★★★ THE ONE THING A READER MUST KNOW BEFORE READING THE SPEC

  §3's prose `A` USED TO SAY the ancilla is released by "**X-basis measurement + a conditional
  phase fixup** (`measure` then `cif`-controlled `Z`)".  **THE SHIPPED GADGET DOES NOT DO THAT** —
  and `SPECS.md` §3 has since been corrected against this file, so what follows is the RECORD of
  that correction (`SPEC_NORM.md` rule 6: the spec file wins) rather than a live disagreement.  All
  three release cells — `gidneyMeasLastRev`, `gidneyMeasInteriorRev`, `gidneyMeasFirstRev`
  (`GidneyPrograms.lean:240/248/257`) — end in `Circ.mz`, which is
  `measure q q ⨾ cif q (X q)` (`GateLang.lean:226`): a COMPUTATIONAL-basis measure-and-reset.
  No Hadamard.  No `CZ`.  **The phase fixup §3 calls the star of the exercise is exactly what is
  missing from the program §3 specifies.**

  ⇒ §3's `N` line — "★ dropping the phase fixup … still computes `a+b` CORRECTLY ON EVERY
  COMPUTATIONAL-BASIS INPUT and is WRONG on superpositions" — was written up as
  `measAdder_N_false_at_coherence`, a named configuration (`n = 2`, `dim = 6`, operands `(2,2)` and
  `(0,0)`) at which the superposition-strength reading of `S` is FALSE.

  ⚠⚠⚠ **AND THE PROGRAM HAS SINCE BEEN CORRECTED OUT FROM UNDER THAT PARAGRAPH.**  The three
  release cells are no longer `Circ.mz`; they are Gidney's X-basis measured AND-uncompute
  `H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)` — the fixup IS in the program.  So the
  configuration above is believed TRUE of the shipped gadget, not false, and it is RETIRED to
  `measAdder_coherence_at_n2` (§5a).  Everything from "⇒ §3's `N` line" up to here is kept as the
  RECORD of a defect that was real when it was written and has been fixed; the LIVE `N` line is
  §5b's `measAdder_N_false_at`, re-derived at `n = 1` on the `R` column, and it is DISCHARGED
  (`measAdder_N_refuted_holds`, §5c).

  ## ★★★★★★ 2026-08-19 — `cb` LEFT `params`, AND THE RECORD REVERSED.  TWO CHANGES, READ BOTH.

  **(1) THE RECORD BASE IS DERIVED, NOT DECLARED.**  A program's slot `c[j]` IS record wire
  `qubits + j`, so the base a program hands its callee must be its OWN declared qubit width.
  `MeasAdder.prog` is now `params n` / `program[q: 3·n, c: n]:` with body
  `gidneyAddMeasured(n, 3·n) @ id()`, and `cbOf` is redefined to the expression the program
  actually passes.  What moved HERE:
  * `cbOf env = 3 * nOf env` (`cbOf_eq`, `rfl`).  ⚠⚠ Leaving `cbOf` reading `"cb"` out of the
    environment would have made it `0` everywhere — `GExpr.eval` returns `0` for an unbound
    variable — and `measAdder_W` would have become UNINHABITED, vacuating `S`, `A`, all three `R`
    lines and every `Consequences` theorem WHILE THE BUILD STAYED GREEN.  See `cbOf`.
  * **`measAdder_W` LOST A CONJUNCT.**  `3 * nOf env ≤ cbOf env` is now `3n ≤ 3n`.  It is deleted
    from `W` and restated as the theorem `measAdder_recSep`; `W`'s arity is 3, deliberately, so
    every consumer fails loudly instead of destructing a vacuous hypothesis.
  * **`W` IS PROVED INHABITED** (`measAdder_W_at`, `measAdder_W_inhabited` at `n = 2`, `dim = 8`)
    and proved NOT everywhere-true (`measAdder_W_false_at_width_one`,
    `measAdder_W_false_at_dim_seven`).  `S`'s precondition is proved inhabited too
    (`measAdder_Encodes_at_the_encoder`) — which was NOT provable at the old aliasing bases.
  * `measAdder_R_count` lost its `∀ cb`: the binding is dead, so the quantifier was decoration.
    The cb-independence evidence moved to `#guard` §7 on the GADGET, where `cb` is still real.
  * `env2`, `envOne` and §7's `E` lost their `("cb", _)` bindings for the same reason, and the
    `n = 1` term and the `n = 1` record `#guard`s moved from slot `0` to slot `3`.

  **(2) THE RELEASE-TO-SLOT MAP REVERSED, AND THE SPEC DOES NOT SEE IT.**  `gidneyMeasReverse` now
  allocates slots in TIME order, so `Circ.measSlots` (a program-order list) is ASCENDING
  `[3n, 4n)` where it used to be DESCENDING, and **slot `3n + k` carries the outcome of cell
  `n − 1 − k`**, not of cell `k`.  MEASURED at `n = 2, 3, 4`.  Does any claim here depend on it?
  **NO, and that is proved rather than asserted**: the only record-facing statements are
  `bandMix` (a uniform mixture over the slot SET — `bandMix_succ_low`), `Encodes`' sixth
  clause, `A2`'s precondition and `measAdder_R_space`'s membership pair, and all four are `∀`s over
  the band with no positional content.  ⇒ `S`, `A`, `N_moves` and all three `R` lines are unmoved.
  ⚠ The corollary, stated so it is not mistaken for a gap: **nothing in this spec pins which
  carry's outcome lands in which slot.**  §7 now pins the allocation with three `#guard`s
  (ascending order, top cell → bottom slot, bottom cell → top slot) so that a future re-reversal
  cannot happen silently, but no `Prop` in §1–§6 constrains it.

  ## ★★ 2026-08-17 — THE RECORD INDEX IS NOW HONOURED, AND THIS SPEC GREW A COLUMN

  `GateLangLower` used to DISCARD `Circ.measure`'s second index, so `measANDNRelease r t c` had to
  measure the carry INTO ITSELF and every outcome was aliased onto the wire it was about to reset.
  The lowering now honours it and the cell is `measANDNRelease r t c s` with `s = cb + i`
  (`GidneyPrograms.lean:145/241-268`, `Exercise/programs/MeasAdder.prog:66/78/89`).  What that
  moved HERE, all of it measured, none of it a weakening:
  * **`cb` became a LIVE parameter of the SPACE column** — it was threaded and unused.  `cbOf`.
  * **`measAdder_R_space` WAS FALSE and is RESTATED.**  It was written on `Circ.wires`, which
    merges qubit indices and record slots; at `cb = 37`, `n = 2` the slots `37, 38` escape
    `[0, 3n)` and refuted it.  It is now split across `Circ.qubitWires` (exactly `[0, 3n)`) and
    `Circ.measSlots` (exactly `[cb, cb+n)`, `n` writes).  ⇒ STRICTLY MORE, on two index spaces.
  * **`measAdder_N_false_at` GREW A FIFTH LIMB** (`_width_one_slots`), refuted in §5c: at `n = 1`
    both releases write slot `cb`, so the record write-once discipline fails.  `N` got harder.
  * **the `n = 1` term and the `n = 2` record-read `#guard` were re-transcribed** —
    `measure 2 0` / `cif 0` in place of `measure 2 2` / `cif 2`, and record slot `cb + i = 1` in
    place of `carry_idx 1 = 5`.
  * **NOTHING IN THE COST OR DEPTH COLUMN MOVED.**  `R_count` is still
    `{t := 7n, toff := n, cliff := 14n−6, rot := 0, meas := n}`, depth still `12n−5` against
    `14n−6` operations, `elabFuel` still `24` with the same two-sided pins, and the `n = 1` cost
    is still `{t := 7, toff := 1, cliff := 17, meas := 2}` — re-measured, not assumed.

  Consequences for the spec, each recorded as a deliberate, visible decision:
  * `measAdder_S` is stated on COMPUTATIONAL-BASIS inputs.  It is **not** weakened to hide the
    limit — the coherent statement is written down, at `measAdder_coherence_at_n2`, and left OPEN
    rather than deleted; and a coherence failure that IS live (at `n = 1`, from the double release)
    is written down too, at `measAdder_N_false_at_coherence_width_one`.
  * `measAdder_A` is stated TWICE, per `SPECS.md` §3's own demand: per-branch (`A1`, a pure output
    density, so exactly one measurement outcome carries weight and its carries are `|0⟩`) and
    outcome-averaged (`A2`, the channel — for EVERY input state, including superpositions, the
    output has zero weight on `carry i = 1`).  ★ `A2` is TRUE even though the coherent `S` is false:
    a measure-and-reset really does clean the wire; what it destroys is the coherence.  That is
    precisely why `SPEC_NORM.md` forbids folding `A` into `S` — here `A` holds at full channel
    strength while `S` does not, so `A` cannot be evidence for `S`.

  Prior art in this repo, all of it consistent, and none of it cited by `SPECS.md` §3 at review
  time (§3 now cites `AdderWeldObstruction` in its `Paper.` line):
  `Arithmetic/MeasuredAdder/MeasuredAdderDef.lean:32-45` (states the correct physics in prose, and
  says the shipped object is "the Boolean model"); `Shor/MeasuredANDNUncompute` (the X-basis channel
  that WOULD be faithful); `GE2021/AdderWeldObstruction.lean` — `meas_annihilates_disagreeing_offdiagonal`,
  `branches_admissible_and_disagree`, `no_weld_exists` — which PROVES the frozen release and the
  physical one are different channels.  That module is the mechanism `N_refuted` will use.

  ## THE TWO PATHS — AND THE ONE PLACE THEY ARE NOT AS SEPARATE AS THE HEADER USED TO CLAIM

  `S`/`A`/`N` speak of `BaseCom` and `c_eval`, and never of `Cost`; `R` speaks of `CostExpr`,
  `Cost` and `circDepth`, and never of `BaseCom`.

  ⚠ **BUT `R` IS ITSELF TWO OBJECTS, AND THAT WAS UNSTATED.**  `measAdder_R_count` is proved on
  `Circ.pevalAt …` (loops SYMBOLIC — nothing elaborates, which is the point).  `measAdder_R_depth`
  is measured on `elabProg` (loops UNROLLED), because the repo ships no loop-preserving depth
  analyser: `Layering.opSupports` unrolls `forRange` at `hi.eval env aenv`.  So the depth line DOES
  go through `elabAt`.  Two remedies, both in the record rather than in prose:
  * `measAdder_R_same_object` — an OBLIGATION that the two R-side objects have the same
    `Circ.costN?` at every `W`-admitted point.  Without it "count `8n−6`" and "depth `7n−4`" are
    claims about two circuits nothing relates.
  * the limitation itself is recorded here rather than left to be discovered.

  ## WHAT IS PROVED HERE AND WHAT IS NOT

  This file is the STATEMENT.  Every obligation is an explicit hypothesis of `measAdderSpec`, so
  the record cannot be built until each is discharged and nothing is hidden.  What IS proved here:
  `measAdder_n_one_is_degenerate` (the `W` bound is load-bearing, by `rfl` on the real term),
  `measAdder_A2_gives_zero_born_probability` (the channel clause has the physical reading it
  claims), `lowerProg_def` / `measAdderSpec_prog` (the spec is about THIS circuit), and the
  `#guard` block (small-scale instantiation checks, per `SPEC_NORM.md` rule 3 — never the claim).

  ## ⚠ ADVERSARIAL REVIEW 2026-08-14 — WHAT THE FIRST DRAFT OF THIS FILE GOT WRONG

  Five statement-level defects, all repaired above/below; three more reported and NOT repaired.

  1. **`R` HAD NO `space` LINE.**  `SPEC_NORM.md`'s format is `count | depth | space`, and
     `SPECS.md` §3's prose carried "space: `n` ancillas, all released mid-circuit".  The Lean spec
     had `R_count` and `R_depth` and nothing else — a MISSING LINE, which the norm calls a defect.
     ⇒ `measAdder_R_space`, and it is two-sided on purpose: an upper bound alone ("every wire
     `< 3n`") is satisfied by a gadget that touches ONE wire.
  2. **THE TWO `R` OBJECTS WERE UNWELDED** (above).  ⇒ `measAdder_R_same_object`.
  3. **`n = 1` WAS CLAIMED AS A FALSIFYING CONFIGURATION AND WAS NOT ONE.**  `SPECS.md` §3 said
     "Also false at `n = 1` (see `W`)", but the file offered only `measAdder_n_one_is_degenerate` — a
     SYNTACTIC equality of elaborated terms.  A term equality is not a refutation of `S`: the
     norm's own worked example ("false at: `n = 0`") is a parameter point at which THE SPEC fails.
     ⇒ `measAdder_N_false_at_width_one`, and `N_false_at` was made a DISJUNCTION so that
     `N_refuted` forces both to be refuted (a conjunction would have let one be dropped).
     ⚠⚠ **THAT REPAIR WAS ITSELF WRONG AND WAS RE-REPAIRED 2026-08-16** — `measAdder_S` at `n = 1`
     is TRUE, so the new disjunct made `N_refuted` UNPROVABLE.  See §5a; the live `N` line is now
     four `R`-column limbs at `n = 1` and all four are refuted.
  4. **THE CITED ANNIHILATION LEMMA DID NOT APPLY TO THE CONFIGURATION AS WRITTEN.**
     `meas_annihilates_disagreeing_offdiagonal` needs `f₁ q = true` (ket) and `f₂ q = false` (bra);
     the draft put the `(0,0)` branch — which reads `0` on the measured carry — on the KET side.
     ⇒ operands swapped, so the cited mechanism applies verbatim rather than after an adjoint.
  5. **`R_count` FIXED `cb := 0`**, a permissive constant in a spec that is otherwise ∀-parametric.
     ⚠⚠ **AND THE `∀ cb` THAT REPAIRED IT HAS SINCE BEEN WITHDRAWN, 2026-08-19** — not because the
     smell came back, but because `cb` left `params` and the quantifier stopped ranging over
     anything the program reads.  The repair now lives on the gadget; see `measAdder_R_count`.
     ⇒ `∀ n cb`.  (`cb` was threaded into the release cells and used by none of them, so this
     cost nothing and closed the smell.  ⚠ SINCE 2026-08-17 `cb` IS USED — it is the base of the
     classical record — but not by the COST, which prices by constructor; re-measured at
     `cb ∈ {0,1,5,37}`, so the `∀ cb` is still free and is now a real fact about the cost model
     rather than a restatement of "unused".)

  NOT repaired, and why:
  * ⚠ **`GadgetSpec.loopsLive` IS STRUCTURALLY VACUOUS FOR THIS PROGRAM.**  `elabAt` unrolls every
    loop, so the elaborated term contains no `forRange` and `loopsRun` hits its `_ => true`
    catch-all.  The guard cannot fire.  This is a defect of the RECORD (`FormalRV/QParamSpec/Norm.lean`),
    owned by the survey lane; repairing it means stating `loopsLive` on the `pevalAt` object, where
    it is genuinely `false` at `n = 2`.  Recorded, not silently inherited.
  * ⚠ **`GadgetSpec` HAS NO `R_space` FIELD.**  `measAdder_R_space` and `measAdder_R_same_object`
    are therefore carried in the `R_depth` SLOT, as named conjuncts — still un-droppable, but the
    record should grow the field.
  * ⚠ **`W` CANNOT CARRY AN INPUT-STATE PRECONDITION** (`W : Nat → VarEnv → Prop`), so "carries
    start `|0⟩`" lives in `Encodes`.  Same record-level limitation.

  ★ WIRED INTO `FormalRV.QParamSpec.lean` (`:80`), so `lake build Exercise` DOES cover it.  ⚠ The line above
  used to say the opposite ("NOT WIRED IN … `lake build Exercise` does NOT cover it"); that has been
  false since 2026-08-14, and a note claiming WEAKER coverage than exists is the same defect class as
  one claiming more — it invites the next lane to skip the build that would have caught the fuel bug
  below.

  ★★ **BUILD STATUS, 2026-08-15 — THE ARGUED GUARDS HAVE NOW BEEN RUN, AND THREE OF THEM FAILED.**
  The previous box recorded that the `Circ.call` placement refactor had left `FormalRV.QParam.Elab`
  red, that every repair here was therefore STATEMENT-LEVEL only, and that "the `#guard`s in §7 in
  particular are ARGUED, not measured, and the next lane to get a green tree must run them before
  believing them."  That lane has landed and they have been run.  What measurement found:

  1. ⚠⚠⚠ **`elabFuel = 16` WAS INSUFFICIENT AT EVERY `n ≥ 3`** — so `elabProg`, the object `S`, `A`
     and three of the four `R` lines are stated about, was a HALF-ELABORATED term at every width but
     `n = 2`.  The floor is 15 at `n ≤ 2` and 19 at `n ≥ 3`; `16` fell in the gap.  Now `24`, pinned
     from both sides.  See `elabFuel`.
  2. ⚠⚠ **THE DEPTH LINE WAS WRONG AND THE FILE KNEW IT** (`7n−4` / `10n−6`, flagged
     "WRONG-AND-FLAGGED rather than replaced by a guess").  Re-derived: `12n−5` against `14n−6`.
     ★ A third, unflagged error surfaced with it: the old attribution of the depth saving to a
     `finalCxCascade` collapsing into one layer is FALSE — maximum ASAP layer width is 2, never `n`.
     See `measAdder_R_depth`.
  3. ⚠ **`measAdder_n_one_is_degenerate` HAS BEEN RE-TRANSCRIBED** from the real elaboration, with
     the dead `CX 2 2` claim deleted as its own note instructed.
  4. ⚠ **ONE `#guard`'s NAME ASSERTED A CIRCUIT FEATURE THAT NO LONGER EXISTS** while the guard kept
     passing for an unrelated reason (§7, the `count 2 ≥ 4` check).  Replaced by attributable ones.

  ★ THE `R_count` VECTOR SURVIVED UNCHANGED: `{ t := 7n, toff := n, cliff := 14n−6, rot := 0,
  meas := n }`, now measured on BOTH `R`-side objects at `n ∈ {2,…,8}`.  So the X-basis correction
  cost exactly what §4 predicted, which is the check that it was a fix and not a different circuit.

  ⇒ **THE LESSON, FOR THE NEXT LANE: an argued `#guard` is not a `#guard`.**  Three of the four
  numbers this file reasoned its way to were wrong, and the one it reasoned about most carefully —
  the `n`-independence of the fuel floor — was wrong in the most expensive way, because the argument
  was CORRECT (`n`-independent on `n ≥ 3`) and simply did not apply at the constant that shipped.
-/
import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
-- ★ 2026-08-17: for `Circ.measSlots` — the RECORD-slot analysis.  It became load-bearing the day
-- the lowering started honouring `Circ.measure`'s second index: `Circ.wires` merges qubit indices
-- and record slots into one list, so once the release writes slot `cb + i` instead of aliasing the
-- carry wire, a `Circ.wires`-based space line is a claim about two different index spaces at once.
-- See `measAdder_R_space`.
import FormalRV.Shor.Program.Elaborate
import FormalRV.Arithmetic.RippleCarryAdder.RippleCarryAdderSpec
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
import FormalRV.QParam.ExH_QFT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.QParamSpec.MeasAdder

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth opWires)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.BQAlgo (read_idx target_idx carry_idx adder_input_F gidney_read_val gidney_target_val)
open FormalRV.QParamSpec.Programs (measAdder)
open Matrix

/-! ## §0. THE FIXED DATA — environment, fuel, and the parameter reader

Everything below is a function of these four constants, so the spec cannot silently be about a
different elaboration than the one the guards measure. -/

/-- **WHERE `measAdder`'s ONE `call` RESOLVES.**  The minimal environment that resolves it — the
`FormalRV/QParamSpec/DJ.lean` house convention (`exerciseGadgets` there, the Gidney library here).

⚠ `FormalRV.QParamSpec.GadgetLibrary.fullEnv` is `exerciseGadgets ++ gidneyGadgets ++ shorGadgets`.  `GadgetEnv.find`
takes the FIRST match, so the `shorGadgets` suffix can never shadow, and the `exerciseGadgets`
prefix defines none of the eleven names in `measAdder`'s closure.  `#guard` §7 checks the two
elaborations agree, so this is a measured claim rather than an assumed one.  `FormalRV.QParamSpec.GadgetLibrary` is not
imported: it writes files at elaboration time and a spec file must have no side effects. -/
def genv : GadgetEnv := gidneyGadgets

/-- **ELABORATION FUEL.**  `Circ.instantiate` spends one unit per constructor LEVEL, and a loop's
trips are unrolled by a `foldl` that passes the SAME `fuel` to every cell (`GateLang.lean:1242`), so
the floor is the nesting depth of the INLINED tree and is INDEPENDENT of `n` ONCE THE INTERIOR LOOP
IS NON-EMPTY — a property of the definition, and now also a measurement.

⚠⚠⚠ **`elabFuel` WAS `16`, AND `16` IS NOT ENOUGH.  MEASURED 2026-08-15; IT REFUTES THE CONSTANT
THIS FILE SHIPPED.**  `16` was chosen when the release cell was `Circ.mz` (`measure ⨾ cif (X)`);
Gidney's X-basis release (`H ⨾ measure ⨾ cif ((X ⨾ CZ ⨾ X) ⨾ X)`) is four constructor levels deeper,
and `16` stopped covering the program the moment that correction landed.  The failure was SILENT:
`elabProg` simply returned a HALF-ELABORATED term at every `n ≥ 3`, and `measAdder_S`, `measAdder_A`,
`measAdder_R_depth`, `measAdder_R_space` and `measAdder_R_same_object` are ALL statements about
`elabProg`.  ⇒ A wrong fuel constant is not a tuning parameter here; it silently changes what the
whole spec is about.  ★ The file's own build-status box said the §7 guards were "ARGUED, not
measured".  This is the argument that was wrong.

**THE FLOOR, MEASURED** — minimal `f` with `elabAt genv [] f (E n) measAdder = elabAt genv [] 64 …`,
with `64` itself pinned stable against `200`:

| `n` | 1 | 2 | 3 | 4 | 5 | 6 | 8 |
|---|---|---|---|---|---|---|---|
| floor | 15 | 15 | **19** | 19 | 19 | 19 | 19 |

★ The step from `15` to `19` at `n = 3` is exactly the caveat the previous docstring reasoned to and
then failed to apply to its own constant: at `n ≤ 2` the interior loop has ZERO trips, so the deepest
path (`gidneyMeasReverse` → `forRange` → `gidneyMeasInteriorRev` → the release → `cif` → the fixup
body) does not exist.  The definitional argument is CORRECT — the floor IS `n`-independent on
`n ≥ 3` — but it is not uniform across the widths `W` admits, and `16` fell in the gap between the
two plateaus.  A one-sided bound measured only at `n = 2` cannot see this.

`24` is the measured floor `19` plus a margin, in `rFuel`'s style.  `#guard` §7 now pins BOTH sides —
`24` agrees with `64` at seven widths, and `18` does NOT at `n = 3` — so the floor is bounded above
and below and neither bound is an argument.

⚠⚠ **`hasCall = false` IS NOT AN ELABORATION GUARD.**  At fuel `8` this program is already call-free
and STILL not elaborated: it prints `measure(3·0+2)`, an unliteralised index.  A lane that certifies
elaboration by `hasCall` will certify a half-elaborated term.  `#guard` §7 pins both facts.
★ Same defect class as the one above — caught here by a guard instead of by an argument. -/
def elabFuel : Nat := 24

/-- **CALL-INLINING FUEL FOR THE `R` PATH.**  `Circ.pevalAt` needs 4 passes here (measured: 3 leaves
a `.call`, and `Circ.costSymN` returns `none` on `.call`).  8 carries a margin.  Unrelated to
`elabFuel`: this one does not elaborate, which is the whole point of the resource path. -/
def rFuel : Nat := 8

/-- The width parameter, read out of the environment exactly as the program reads it. -/
def nOf (env : VarEnv) : Nat := (GExpr.var "n").eval env []

/-- **THE RECORD BASE.  IT IS `3n`, IT IS DERIVED FROM THE PROGRAM, AND IT IS NO LONGER FREE.**

★ NEW 2026-08-17, AND IT IS NOT COSMETIC.  `cb` used to be a parameter the three release cells
threaded and none of them used — the file said so, twice, and quantified `R_count` over it on the
strength of that.  It became the base of the classical record when the lowering started honouring
`Circ.measure`'s second index: `measANDNRelease r t c s` writes an outcome to RECORD SLOT `s`
instead of aliasing it onto the carry wire.

★★★★★★ **2026-08-19 — `cb` LEFT `params`, AND THIS DEFINITION IS THE WHOLE CONTRACT.**  A
program's slot `c[j]` IS record wire `qubits + j`, so the base a program hands its callee cannot be
a free parameter: it must be that program's OWN declared qubit width.  `MeasAdder.prog` now reads
`params n` / `program[q: 3·n, c: n]:` with body `gidneyAddMeasured(n, 3·n) @ id()`, and MEASURED
(`repr` of the shipped `FormalRV.QParamSpec.Programs.measAdder`) the term is

  `Circ.call "gidneyAddMeasured" [.var "n", .mul (.lit 3) (.var "n")] MapExpr.idM`.

The definition below is therefore LITERALLY the expression the program passes, not a paraphrase of
it — which is why it is written in `GExpr` and not as `3 * nOf env`.  If the `.prog` file ever
hands its callee a different base, this line is visibly the WRONG one instead of accidentally the
right one.  `cbOf_eq` is the `rfl` bridge to the arithmetic form, so nothing downstream has to
unfold a `GExpr` to reason about it.

⚠⚠ **AND THE OBVIOUS NON-EDIT WOULD HAVE SILENTLY VACUATED THE ENTIRE FILE.**  `GExpr.eval`'s var
arm returns `0` for an UNBOUND variable (`GateLang.lean:79`).  So leaving `cbOf env :=
(GExpr.var "cb").eval env []` in place after `cb` left `params` gives `cbOf env = 0` at EVERY
environment — MEASURED: `cbOf [("n", 2)] = 0`.  `measAdder_W`'s `3 * nOf env ≤ cbOf env` would then
read `3n ≤ 0`, contradicting its own `2 ≤ nOf env`; `measAdder_W` would have NO INHABITANT and
`measAdder_S`, `measAdder_A`, `measAdder_R_depth`, `measAdder_R_space`, `measAdder_R_same_object`,
`measAdder_N_moves` and every theorem in `Consequences` would be VACUOUSLY TRUE — with the build
green, no `sorry`, and no error anywhere in the column.  `measAdder_W_at` and
`measAdder_W_inhabited` below exist precisely so that this failure mode can never be silent
again. -/
def cbOf (env : VarEnv) : Nat :=
  (GExpr.mul (GExpr.lit 3) (GExpr.var "n")).eval env []

/-- ★ **THE BRIDGE, BY `rfl`: THE RECORD BASE IS THREE TIMES THE WIDTH.**  Every site that used to
carry `3 * nOf env ≤ cbOf env` as an assumption discharges it from `measAdder_recSep` below, and
every site that has to compute with the base uses this. -/
theorem cbOf_eq (env : VarEnv) : cbOf env = 3 * nOf env := rfl

/-- The elaborated program — the canonical path's first arrow, at a fixed fuel. -/
def elabProg (env : VarEnv) : Circ := elabAt genv [] elabFuel env measAdder

/-- The lowered program — the canonical path's second arrow.  `S`, `A` and `N` are statements about
THIS, and about nothing that merely resembles it. -/
noncomputable def lowerProg (dim : Nat) (env : VarEnv) : Option (BaseCom dim) :=
  (elabProg env).toBaseCom [] dim env 0

/-- ★ The abbreviation is the record's own expression, so no field can drift from it. -/
theorem lowerProg_def (dim : Nat) (env : VarEnv) :
    lowerProg dim env = (elabAt genv [] elabFuel env measAdder).toBaseCom [] dim env 0 := rfl

/-! ## §1. `W` — WELL-FORMEDNESS.  Highest priority: without it the claim is about another operator. -/

/-! ### **★★★★★ `W`: `2 ≤ n` AND `3n ≤ dim`.**  ∀-parametric in `dim` and `env`.

⚠ 2026-08-20 — THIS IS A MODULE DOC, NOT A DOCSTRING, AND IT HAS TO BE: it now ends at a `spec_def`
command, which is not a declaration and cannot carry a doc comment (`unexpected token 'spec_def';
expected 'lemma'`).  `FormalRV/QParamSpec/DJ.lean` §2 has the same shape for the same reason.
⚠ AND NOTHING IN HERE MAY SPELL A COMMENT OPENER, even inside backticks: Lean block comments NEST,
so one costs the file an `unterminated comment` at EOF.

`2 ≤ n` is not tidiness — it IS this gadget's wire-distinctness condition, and `SPEC_NORM.md`'s own
opening example is the failure it prevents.  `gidneyLast i` and `gidneyMeasLastRev i` read the
PREVIOUS carry at `3(i−1)+2`; at `i = 0` ℕ-subtraction truncates and that is `3·0+2` — the gate is
`CX 2 2`, a self-controlled CNOT, whose `uc_eval` is `pad_ctrl dim 2 2 σx` and is NOT a
permutation (`FormalRV.QParam.ExD.cnot_self_annihilates` / `_doubles`,
`ExD_CtrlEmbedIte.lean:496/507`: it annihilates the `f 2 = true` half of the basis and DOUBLES the
other).  ⚠ That module does not build today (`:565:26 unsolved goals`, `sorryAx`, pre-existing and
git-clean), so it is cited, not imported; `measAdder_n_one_is_degenerate` below carries the part of
the witness that needs no import.

`3n ≤ dim` is the band bound: for `n ≥ 2` the footprint is exactly `[0, 3n)` (`#guard` §7).  At
`n = 1` the same program writes wires `3` and `4`, i.e. outside the band its own `n` licenses —
a THIRD degeneracy at `n = 1`, on top of the two self-controlled CNOTs and the doubled release.

⚠ **WHAT `W` CANNOT SAY.**  `W`'s type is `Nat → VarEnv → Prop`: it sees the parameters, never the
state.  The input-state precondition (carries start `|0⟩`, records start `|0⟩`) therefore lives
inside `S` and `A`, as `Encodes`.  This is a limitation of the record, recorded here rather than
left to be noticed.

## ★★★★★★ 2026-08-18 — `W` GREW THE RECORD-BAND CLAUSES, AND EVERY ONE OF THEM IS LOAD-BEARING

`W` used to be `2 ≤ n ∧ 3n ≤ dim` and said NOTHING about `cb`.  That was survivable only while the
lowering DISCARDED `Circ.measure`'s record index; since it honours it, `cb` is the base of a real
`n`-slot classical register and an unconstrained `cb` makes THREE separate obligations false:

* **`measAdder_R_depth` WAS REFUTED** at `n = 2, cb = 1, dim = 6` — all three inside the old `W`.
  `Layering.opSupports` puts qubits and record slots in ONE index space, so an aliasing slot
  serialises a cell and the ASAP depth is `20`, not `12n − 5 = 19`
  (`MeasAdderDepth.measAdder_R_depth_old_W_is_false`).
* **`measAdder_S` AND `measAdder_A`'s `A1` WERE UNSATISFIABLE.**  At `cb = 0` the record band
  `[0, n)` sits ON the data band: slot `0` IS `read_idx 0`.  `MeasAdderState`'s
  `measAdder_record_band_collides_at_env2` proved the collision and
  `measAdder_Encodes_forces_dirty_record` proved that `S`'s own encoding precondition then puts a
  `1` in the slot the first release writes — where the write XORs back to `0`, the `cif` guard reads
  `false`, and the reset NEVER FIRES.  ⚠ 2026-08-19: `env2` is `[("n", 2)]` and `cbOf env2 = 6`, so
  those two theorems no longer have a colliding configuration to be about — they belong on a raw
  `gidneyAddMeasured(2, 0)` call.  The COLLISION IS STILL REAL at such a call; what has gone is any
  way for `measAdder` to be in it.
* **THE CHANNEL ITSELF NEEDS `cb + n ≤ dim`** — a release into a slot `≥ dim` is not a wire.

⇒ `3n ≤ cb` (SEPARATION: the record band sits strictly above the qubit band `[0, 3n)`) and
`cb + n ≤ dim` (CONTAINMENT: the whole band is inside the register).  Both are ordinary
well-formedness of a DECLARED classical register, which is exactly what `W` is for.

★ **SEPARATION SUBSUMES THE OLD DEPTH GUARD.**  `measAdder_R_depth`'s depth conjunct used to be
guarded by `cbOf env % 2 = 0`, a parity condition that happens to exclude two aliasing bases.
`3n ≤ cb` gives `2n ≤ cb`, which is `MeasAdderDepth.measAdder_RecSep_of_high` — the separation the
schedule needs — outright.  ⇒ the guard is REMOVED rather than left as a second mechanism for the
same fact.

## ★★★★★★ 2026-08-19 — THE SEPARATION CONJUNCT LEFT `W`, BECAUSE IT IS NOW A **THEOREM**

`cb` left `params` and the base is `3n` (`cbOf`).  `3 * nOf env ≤ cbOf env` is therefore
`3n ≤ 3n`: TRUE at every environment, refutable at none.  A conjunct of a well-formedness
predicate that NO input can violate is not a precondition — it is the "permissive constant / clause
never instantiated" shape, and leaving it in `W` would let seven downstream files go on destructing
a hypothesis that carries no information while the docstring above claims it constrains callers.

⇒ it is DELETED from `W` and RE-STATED, unconditionally, as `measAdder_recSep`.  Nothing is lost:
every site that used to obtain it from `hW` obtains it from a theorem instead, and the fact is now
available at environments `W` does NOT admit (`n = 1`, and every `dim`) where the hypothesis form
could not reach.  ⚠ `W`'s ARITY CHANGED, 4 conjuncts to 3 — deliberately, so that every consumer
fails LOUDLY at its `obtain` and has to look at this note rather than silently inheriting a
vacuous hypothesis.

★ `3 * nOf env ≤ dim` is KEPT even though `cbOf env + nOf env ≤ dim` (= `4n ≤ dim`) implies it.
That redundancy is NOT new — it was already implied by the old `3n ≤ cb ∧ cb + n ≤ dim` pair — and
the two conjuncts name two different bands (`[0, 3n)` qubits, `[0, 4n)` device).  Removing it would
leave `W` with no clause naming the qubit band, which is what `measAdder_R_space`'s upper bound and
`measAdder_S_at_width_one`'s weakened band clause are stated against.  Recorded here as a KNOWN
redundancy rather than removed on a second front.

## ★★★★★★ 2026-08-20 — THE THREE CLAUSES ARE NOT WRITTEN IN THIS FILE ANY MORE

They are the `requires` line of `Exercise/programs/MeasAdder.prog`'s `spec program:` block, and
`measAdder_requires` below IS that line's parse (`spec_def` — the same mechanism, the same file
read and the same `parseChecked` as `prog_def measAdder`).  `measAdder_W` is the `holds` of it
under the ONE interpreter.  So the precondition and the circuit it is a precondition FOR now come
from one text, and the Lean copy that could drift is gone.

⚠ **`cb` IS NOT A `params` ENTRY, AND THE THIRD CLAUSE IS STILL EXPRESSIBLE.**  The parser refuses
any free name in a `requires` that is not `dim` or a declared parameter, and `MeasAdder.prog`
declares only `n` — deliberately (see `cbOf`: a program's record base MUST be its own qubit
width, not a free parameter).  The clause is written `3·n + n ≤ dim`, spelling the base as the
expression the program actually passes.  That is not a paraphrase: `cbOf` is DEFINED as
`GExpr.mul (GExpr.lit 3) (GExpr.var "n")`, which is exactly the sub-tree the parser produces for
`3·n` (MEASURED, `repr` of the parse), and that is why `measAdder_W_eq` is an `Iff.rfl` rather
than an `omega`. -/
spec_def measAdder_requires from "programs/MeasAdder.spec" for "program"

/-- **`measAdder_W dim env` — the precondition, as the record's `W` field.**  The `holds` of the
parsed `requires`; see the three clauses above and in the `.prog` file. -/
def measAdder_W (dim : Nat) (env : VarEnv) : Prop :=
  measAdder_requires.holds dim env []

/-- ★★★ **THE PIN: THE PARSED PRECONDITION IS THE ONE THIS FILE ALWAYS PROVED UNDER.**

`Iff.rfl` — a DEFEQ, not an equivalence, so every consumer that projects `measAdder_W`
(`hw.1`, `hw.2.2`) or `rintro`s it keeps working untouched.

⚠ WHERE IT IS NEEDED EXPLICITLY.  An `obtain ⟨…⟩ := hw` takes its hypotheses' STATED types from
whnf of `measAdder_W dim env`, which names `GExpr.eval (("dim", dim) :: env) …` rather than
`nOf env` / `cbOf env`.  Those are defeq, but `omega` matches atoms SYNTACTICALLY, so an `obtain`
whose results feed `omega` (or `simp`/`linarith`) must go through `(measAdder_W_eq _ _).mp` to
recover the `nOf`/`cbOf` spelling. -/
theorem measAdder_W_eq (dim : Nat) (env : VarEnv) :
    measAdder_W dim env ↔
      (2 ≤ nOf env ∧ 3 * nOf env ≤ dim ∧ cbOf env + nOf env ≤ dim) := Iff.rfl

/-- **★★★★★ SEPARATION: THE RECORD BAND SITS EXACTLY ON TOP OF THE QUBIT BAND — UNCONDITIONALLY.**

This was the third conjunct of `measAdder_W` until 2026-08-19.  It is now a theorem, at EVERY
environment, because the program passes its own qubit width `3·n` as the record base.  Sites that
carried it as a hypothesis (`MeasAdderSpace.encodes_one_one`'s `hcb`,
`MeasAdderDepth.measAdder_RecSep_of_high`'s `2 * nOf env ≤ cbOf env`, `MeasAdderState.MxL_*`'s
`hcbn`) discharge it from here.

⚠ It is an EQUALITY, not an inequality with slack: `cbOf env = 3 * nOf env` exactly (`cbOf_eq`).
Any consumer that wants STRICT separation `3 * nOf env < cbOf env` is asking for something FALSE. -/
theorem measAdder_recSep (env : VarEnv) : 3 * nOf env ≤ cbOf env :=
  Nat.le_of_eq (cbOf_eq env).symm

/-- **★★★★★★ `W` IS INHABITED, PARAMETRICALLY, AND HERE IS THE POINT.**

The anti-vacuity obligation `cbOf`'s docstring names.  At the canonical environment `[("n", n)]`
the three conjuncts are `2 ≤ n`, `3n ≤ dim` and `4n ≤ dim`, so ANY device of `4n` wires or more
admits the program — MEASURED (`Circ.wires` of the elaborate is exactly `[0, 4n)`), so `4n` is not
a margin, it is the footprint.

⚠ Without this theorem the whole file is one typo away from silence: see `cbOf`.

⚠ 2026-08-20: goes through `(measAdder_W_eq _ _).mpr`.  Building the triple DIRECTLY still
type-checks (it is a defeq), but the two `rw [hn']` steps do not: after the migration the goal
names `GExpr.eval (("dim", dim) :: env) …`, and `rw` is SYNTACTIC. -/
theorem measAdder_W_at (n dim : Nat) (hn : 2 ≤ n) (hd : 4 * n ≤ dim) :
    measAdder_W dim [("n", n)] := by
  have hn' : nOf [("n", n)] = n := rfl
  have hc' : cbOf [("n", n)] = 3 * n := rfl
  exact (measAdder_W_eq dim [("n", n)]).mpr
    ⟨by rw [hn']; exact hn, by rw [hn']; omega, by rw [hn', hc']; omega⟩

/-- ★ The smallest admitted point, exhibited: `n = 2` on a `dim = 8` device. -/
theorem measAdder_W_inhabited : measAdder_W 8 [("n", 2)] := measAdder_W_at 2 8 (by omega) (by omega)

/-- ⚠ **AND `W` IS NOT EVERYWHERE-TRUE — `n = 1` IS EXCLUDED AT EVERY `dim`.**  Without this,
"inhabited" would be compatible with `W = True`, which is the other half of the anti-vacuity
obligation.  This is the `2 ≤ n` clause doing its job; `measAdder_N_refuted_holds` (§5c) is what
makes it load-bearing rather than tidy. -/
theorem measAdder_W_false_at_width_one (dim : Nat) : ¬ measAdder_W dim [("n", 1)] := by
  intro hw
  obtain ⟨h, -, -⟩ := (measAdder_W_eq dim [("n", 1)]).mp hw
  rw [show nOf [("n", 1)] = 1 from rfl] at h
  omega

/-- ⚠ **AND A DEVICE OF `3n` WIRES IS EXCLUDED TOO** — the qubit band alone is not enough now that
the record band is real and sits above it.  `dim = 7` at `n = 2` fails CONTAINMENT (`6 + 2 ≤ 7` is
false) while passing the old band bound `3n = 6 ≤ 7`, so this control separates the two clauses
instead of restating one of them. -/
theorem measAdder_W_false_at_dim_seven : ¬ measAdder_W 7 [("n", 2)] := by
  intro hw
  obtain ⟨-, -, h⟩ := (measAdder_W_eq 7 [("n", 2)]).mp hw
  rw [show nOf [("n", 2)] = 2 from rfl, show cbOf [("n", 2)] = 6 from rfl] at h
  omega

/-- **THE INPUT ENCODING**, shared by `S` and `A` as a PRECONDITION (not as an obligation — it is
not restated, it is assumed).  `|a⟩` on the read wires, `|b⟩` on the target wires, `|0⟩` on the
carries; `f` is otherwise arbitrary, which is what makes `S`'s frame clause meaningful.

Deliberately stated per-wire rather than as `f = adder_input_F n a b`: the gadget must be usable
INSIDE a larger register, and pinning `f` outside the band would silently forbid that.

★★ **THE SIXTH CLAUSE IS THE RECORD CONTRACT, ADDED 2026-08-18.**  `RECORDS DEFAULT TO 0` is one of
the three rules that make the classical register tame, and it is a statement about the STATE, so
`W` cannot carry it (`W : Nat → VarEnv → Prop`).  It is load-bearing and not tidiness: a record
write is `r := r XOR outcome`, so on a slot that already holds `1` the write cancels, the `cif`
guard reads `false`, and the release's reset never fires —
`MeasAdderState.mxInto_chan_mixture`'s `hf` is exactly this hypothesis and
`measAdder_Encodes_forces_dirty_record` is the configuration that violates it.

★★ **2026-08-19 — THE SIXTH CLAUSE STOPPED FIGHTING THE THIRD.**  No text changed here, but the
clause now reads slots `[3n, 4n)` (`cbOf = 3n`), which MEASURED is exactly the set
`Circ.measSlots` writes.  While `cb` was free, an instance at `cb = 0` made clause 6 demand
`f i = false` for `i < n` while clause 3 demanded `f (read_idx i) = a.testBit i` and
`read_idx 0 = 0` — the collision `MeasAdderState.measAdder_Encodes_forces_dirty_record` is about.
That collision is now unreachable, and `measAdder_Encodes_at_the_encoder` below proves the
precondition is satisfied by the file's own encoder, so `S` and `A1` are not conditioned on an
empty hypothesis. -/
def Encodes (env : VarEnv) (a b : Nat) (f : Nat → Bool) : Prop :=
  a < 2 ^ nOf env ∧ b < 2 ^ nOf env
    ∧ (∀ i, i < nOf env → f (read_idx i) = a.testBit i)
    ∧ (∀ i, i < nOf env → f (target_idx i) = b.testBit i)
    ∧ (∀ i, i < nOf env → f (carry_idx i) = false)
    ∧ (∀ i, i < nOf env → f (cbOf env + i) = false)

/-- ★ `adder_input_F` is `false` everywhere above the data band — its own `decide (k / 3 < n)`
guard.  Needed for clause 6 of `Encodes`, and stated separately because it is a fact about
`RippleCarryAdderSpec`'s encoder rather than about this gadget. -/
theorem adder_input_F_eq_false_of_band_le (n a b k : Nat) (h : 3 * n ≤ k) :
    adder_input_F n a b k = false := by
  have hd : ¬ (k / 3 < n) := by omega
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h3 | h3 | h3 <;>
    simp [adder_input_F, h3, hd]

/-- **★★★★★ `S`'s AND `A1`'s PRECONDITION IS INHABITED — BY THE FILE'S OWN ENCODER.**

The anti-vacuity companion to `measAdder_W_inhabited`: `W` having a point is worthless if
`Encodes` has none at that point, since `measAdder_S` is `∀ a b f, Encodes … → …`.

⚠ **THIS WAS NOT PROVABLE AT AN ALIASING BASE, AND THAT IS THE CONTENT.**  Clause 6 asks for
`f (cbOf env + i) = false`; at `cbOf = 3n` those indices are `≥ 3n`, where `adder_input_F` is
identically `false`, so the encoder satisfies it for FREE.  At `cbOf env = 0` — the base the old
`W` admitted — clause 6 would have demanded `adder_input_F n a b i = false` for every `i < n`,
which contradicts clause 3 at `i = 0` for any odd `a` (`read_idx 0 = 0`). -/
theorem measAdder_Encodes_at_the_encoder (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Encodes [("n", n)] a b (adder_input_F n a b) := by
  have hn : nOf [("n", n)] = n := rfl
  have hc : cbOf [("n", n)] = 3 * n := rfl
  refine ⟨by rw [hn]; exact ha, by rw [hn]; exact hb, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hn] at hi; simp [adder_input_F, read_idx, Nat.mul_comm 3 i, hi]
  · intro i hi; rw [hn] at hi
    have h1 : (i * 3 + 1) % 3 = 1 := by omega
    have h2 : (i * 3 + 1) / 3 = i := by omega
    simp [adder_input_F, target_idx, Nat.mul_comm 3 i, h1, h2, hi]
  · intro i hi; simp [adder_input_F, carry_idx]
  · intro i hi
    rw [hn] at hi; rw [hc]
    exact adder_input_F_eq_false_of_band_le n a b (3 * n + i) (by omega)

/-! ## §2. `S` — SEMANTIC ACTION, on the canonical path, ∀-parametric

## ★★★★★★ 2026-08-18 — THE OUTPUT OF A MEASURED-UNCOMPUTE ADDER IS CLASSICAL-QUANTUM

`measAdder_S` demanded `c_eval C (pureOf dim f) = pureOf dim g`, a PURE output.  That was
satisfiable only because the old lowering DISCARDED the record: the release measured the carry into
ITSELF and then reset it, so the outcome was destroyed and the channel really was pure.  Keeping
the outcome — the entire point of a classical register — makes the state CLASSICAL-QUANTUM, and
`FormalRV/QParamSpec/MeasAdderState.lean` PROVES it: one release gives
`½ • pureOf (update (relA c f) s true) + ½ • pureOf (relA c f)` (`release_channel`) and
`mxInto_output_not_pureOf` shows NO `pureOf` equals it.  ⇒ the pure-state `S` was an UNSATISFIABLE
obligation of `measAdderSpec`, not merely an unproved one.

★★★ **AND THE HONEST STATEMENT IS STRICTLY STRONGER THAN THE ONE IT REPLACES.**  The two branches
of a release differ in the RECORD SLOT ONLY — the qubit content is identical in both.  Under
write-once, records-start-`0` and explicit slots (and `W`'s new `3n ≤ cb`, which puts the whole
record band above the qubit band), the whole `n`-release program's output is the UNIFORM MIXTURE
over the record band `[cb, cb+n)` with ONE qubit content, and that content is the answer.  So `S`
now says: the channel output IS `bandMix dim cb n g` — "the qubits hold `a+b` in EVERY branch, and
the record holds the outcomes" — where the old form could only ever have spoken about one branch.
`bandMix dim cb 0` IS `pureOf dim`, so the old statement is literally the `n = 0` special case of
the new one. -/

/-- **THE UNIFORM MIXTURE OVER THE RECORD BAND `[cb, cb+m)`, WITH ONE QUBIT CONTENT `g`.**

The honest output shape of a program whose only measurements are `m` X-basis releases writing `m`
distinct, initially-`|0⟩` record slots: `2^m` equally weighted branches that differ ONLY in which
slots read `1`.  The peel is at the TOP slot `cb + m − 1`.

★★★★★★ **2026-08-19 — AND THE PEEL NOW AGREES WITH THE PROGRAM'S RELEASE ORDER, WHICH IT DID NOT
BEFORE.**  `gidneyMeasReverse` allocates its slots in TIME ORDER since the program-layer fix: the
`k`-th measurement IN TIME writes slot `cb + k`, so `gidneyMeasLastRev` (which runs FIRST, on cell
`n−1`) writes the BOTTOM slot `cb`, and `gidneyMeasFirstRev` (which runs LAST, on cell `0`) writes
the TOP slot `cb + n − 1`.  MEASURED, `Circ.measSlots` in program order:

  `n = 2 → [6, 7]`   `n = 3 → [9, 10, 11]`   `n = 4 → [12, 13, 14, 15]`   (ASCENDING)

It used to be DESCENDING (`[11, 10, 9]` at `n = 3`) because each cell wrote the slot named by its
own index.  ⇒ the LAST statement of the sequence is now the one that writes the TOP slot, which is
the slot `bandMix` peels — the direction `MeasAdderState.MxL_seq` induces in.  This docstring's
sentence about the release order was written for the old allocation and is corrected here.

★★ **WHAT THIS DEFINITION DOES *NOT* SAY — AND IT IS THE ANSWER TO "DID THE REVERSAL BREAK THE
SPEC?".**  `bandMix dim cb m g` depends on the program through `cb` and `m` ONLY.  Its recursion
generates all `2^m` assignments of the slots `[cb, cb+m)` with EQUAL weight, so it is a symmetric
function of that slot SET: it does not say which release wrote which slot.  ⇒ that no permutation
of the record — in particular the time-order reversal above — changes it is TRIVIAL: there is no
release-to-slot map in the term to permute.  ★ The NON-trivial half is that the value does not
depend on the order the slots are PEELED, and `bandMix_succ_low` PROVES that at every `m` (peel the
bottom, re-base upward, land on the same matrix).  ⚠ Until 2026-08-19 only the `m = 2` case was
proved (`bandMix_slot_order_blind`, now DELETED); `bandMix_two_peels_agree` keeps that instance as
a two-rewrite witness.  ⇒ `measAdder_S`, `measAdder_A`'s `A1` and `measAdder_N_moves` are
UNAFFECTED by the reversal.  The other three record-facing clauses are symmetric by inspection, each being a `∀` over
the band: `Encodes`' sixth clause, `measAdder_A`'s `A2` precondition, and `measAdder_R_space`'s
membership pair (a SET statement plus a LENGTH, never a positional one).
⚠ The corollary is worth stating plainly: **NOTHING in this spec pins which carry's outcome lands
in which slot.**  If that is wanted it is a NEW clause, not a consequence of one already here.

★ **IT IS NOT A GUESS ABOUT THE SHAPE.**  `bandMix dim cb 1` is EXACTLY the proved channel of the
shipped release cell, slot and all (`MeasAdderState.bandMix_one_is_the_release` +
`release_channel`).  ⚠ Moved here from `MeasAdderState.lean` on 2026-08-18 because `measAdder_S`
is stated with it and the spec file is upstream of the proof file. -/
noncomputable def bandMix (dim cb : Nat) : Nat → (Nat → Bool) → DensityMat dim
  | 0,   g => pureOf dim g
  | m+1, g => ((1 : ℂ) / 2) • (bandMix dim cb m g + bandMix dim cb m (update g (cb + m) true))

/-- **★★★★★★ THE BAND PEELS FROM THE BOTTOM TOO, AT *EVERY* WIDTH — 2026-08-19.**

`bandMix` is DEFINED peeling the TOP slot `cb + m`.  This says the BOTTOM slot `cb` may be peeled
instead, re-basing the residual band to `[cb+1, cb+1+m)`, and the two land on the SAME matrix.
∀ `m`, ∀ `g`, ∀ `cb`, ∀ `dim` — no width instantiated, nothing decided.

★★★ **WHY THIS IS THE ORDER-BLINDNESS STATEMENT AND THE `m = 2` THEOREM IT REPLACES WAS NOT.**  The
mixture's value must not depend on the order the slots are peeled, because the PROGRAM's release
order is not the definition's peel order: `gidneyMeasReverse` writes the BOTTOM slot `cb` FIRST in
time (`gidneyMeasLastRev`) and the TOP slot `cb+n−1` LAST (`gidneyMeasFirstRev`), while `bandMix`
peels the top first.  This lemma is exactly what lets the ledger be composed in the program's
direction: it carries `MeasAdderState.MxL_push'` and hence `MxL_seq'`, the ASCENDING composition
rule ("first in time writes the BOTTOM slots").  ⇒ `MxL_seq` and `MxL_seq'` — opposite slot
conventions — have the SAME conclusion `MxL … base (m+k) (a ⨾ b) (Fb ∘ Fa)`.  THAT identity is the
order-blindness, and it is proved parametrically.

⚠ **IT SUPERSEDES `bandMix_slot_order_blind`, WHICH WAS PROVED ONLY AT `m = 2` AND IS DELETED.**
That theorem is this one at `m = 1` followed by one unfolding, and its own docstring flagged the
general `m` case as NOT claimed.  The general case is now claimed and proved. -/
theorem bandMix_succ_low (dim cb : Nat) :
    ∀ (m : Nat) (g : Nat → Bool),
      bandMix dim cb (m + 1) g
        = ((1 : ℂ) / 2) • (bandMix dim (cb + 1) m g
            + bandMix dim (cb + 1) m (update g cb true)) := by
  intro m
  induction m with
  | zero => intro g; rfl
  | succ m ih =>
      intro g
      have hb : cb + (m + 1) = cb + 1 + m := by omega
      have hu : update (update g (cb + (m + 1)) true) cb true
          = update (update g cb true) (cb + 1 + m) true := by
        rw [hb]; exact update_comm g (cb + 1 + m) cb true true (by omega)
      show ((1 : ℂ) / 2) • (bandMix dim cb (m + 1) g
          + bandMix dim cb (m + 1) (update g (cb + (m + 1)) true)) = _
      rw [ih g, ih (update g (cb + (m + 1)) true), hu, hb]
      show _ = ((1 : ℂ) / 2) • (((1 : ℂ) / 2) • (bandMix dim (cb + 1) m g
            + bandMix dim (cb + 1) m (update g (cb + 1 + m) true))
          + ((1 : ℂ) / 2) • (bandMix dim (cb + 1) m (update g cb true)
            + bandMix dim (cb + 1) m (update (update g cb true) (cb + 1 + m) true)))
      simp only [smul_add]
      abel

/-- ★ The `m = 2` statement the deleted `bandMix_slot_order_blind` made: peeling `cb` first and
`cb + 1` second gives what the definition reaches by peeling `cb + 1` first.  Kept as a WITNESS
that `bandMix_succ_low` really does say what the old theorem said, at the width the file's own
`#guard`s run at — it is two rewrites, not a second proof. -/
theorem bandMix_two_peels_agree (dim cb : Nat) (g : Nat → Bool) :
    bandMix dim cb 2 g
      = ((1 : ℂ) / 2) • (((1 : ℂ) / 2) • (pureOf dim g + pureOf dim (update g (cb + 1) true))
          + ((1 : ℂ) / 2) • (pureOf dim (update g cb true)
              + pureOf dim (update (update g cb true) (cb + 1) true))) := by
  rw [bandMix_succ_low dim cb 1 g]
  show ((1 : ℂ) / 2) • (((1 : ℂ) / 2) • (pureOf dim g + pureOf dim (update g (cb + 1 + 0) true))
      + ((1 : ℂ) / 2) • (pureOf dim (update g cb true)
          + pureOf dim (update (update g cb true) (cb + 1 + 0) true))) = _
  rw [Nat.add_zero]

/-- ★ At zero releases the mixture IS the pure state — so the pre-2026-08-18 `S` is the `m = 0`
instance of the new one, and nothing has been traded away. -/
theorem bandMix_zero (dim cb : Nat) (g : Nat → Bool) : bandMix dim cb 0 g = pureOf dim g := rfl

/-- **★★★★★★ `S`: `|a⟩|b⟩ ↦ |a⟩|(a+b) mod 2ⁿ⟩`, ON THE CANONICAL PATH, ∀ n ≥ 2, ∀ a, b, ∀ dim.**

Identical in content to the Cuccaro line (`SPECS.md` §I1 / `FormalRV.QParam.ExI.adder_S`) — that
identity IS §3's point: same `S`, different `A` and `R`.  Shaped after `ExI.adder_S_density`
(`ExI_Adder.lean:492`), the repo's own `c_eval` form of an adder's action, and using its decoders
`gidney_read_val` / `gidney_target_val` (`RippleCarryAdderSpec.lean:77`) rather than new ones.

Four clauses, and the last two are why this is not `adder_S`:
* the output density is `bandMix dim cb n g` — the uniform mixture over the record band with ONE
  qubit content `g`.  ⚠⚠ **THIS CLAUSE WAS `pureOf dim g` AND THAT WAS UNSATISFIABLE** (§2's
  header): the release keeps its outcome, so the output is classical-quantum.  What the mixture
  form says, and the pure form could not, is that the SAME `g` describes the qubits in EVERY
  measurement branch — i.e. the algorithm is correct whatever the `2^n` outcomes turn out to be,
  which is the whole content of "measured uncomputation";
* `gidney_target_val n g = (a+b) % 2^n` — the deliverable;
* `gidney_read_val n g = a` — the addend survives;
* `∀ k ≥ 3n, g k = f k` — the FRAME: nothing outside the band moves, which is what lets this
  gadget be called from inside a bigger circuit.  ★ It covers the record band too (`3n ≤ cb`), and
  there it says the QUBIT content leaves the slots alone; the slots' own contents are the mixture.

⚠ **THIS IS THE BASIS-STATE READING, AND THAT IS A DELIBERATE, VISIBLE LIMIT.**  The
superposition-strength reading is `measAdder_N_false_at`, and it is FALSE for this program.  `S` is
not silently weakened to fit: the strong claim is written down and refuted, in the same file.

⚠ `S` says NOTHING about the carry wires.  That is `A`'s job (`SPEC_NORM.md` §3), and the two are
independent: `A2` below is true at channel strength while `S` fails there. -/
def measAdder_S (dim : Nat) (env : VarEnv) (C : BaseCom dim) : Prop :=
  ∀ (a b : Nat) (f : Nat → Bool), Encodes env a b f →
    ∃ g : Nat → Bool,
      c_eval C (pureOf dim f) = bandMix dim (cbOf env) (nOf env) g
        ∧ gidney_target_val (nOf env) g = (a + b) % 2 ^ nOf env
        ∧ gidney_read_val (nOf env) g = a
        ∧ ∀ k, 3 * nOf env ≤ k → g k = f k

/-! ## §3. `A` — ANCILLA CLEANLINESS.  Mandatory, never folded into `S`, and stated TWICE. -/

/-- **★★★★★★ `A`: EVERY CARRY ANCILLA COMES BACK TO `|0⟩` — PER BRANCH *AND* ON AVERAGE.**

`SPECS.md` §3's `A` line demands BOTH readings — per-branch on a basis input, and outcome-averaged
as a channel.  Both are stated here, as `A1` and `A2`, and neither implies the other.

**`A1` — PER BRANCH, AFTER ITS FIXUP.**  On a basis input the output density is
`bandMix dim cb n g`: the `2^n` measurement branches differ ONLY in the record slots, they share
the single qubit content `g`, and `g (carry i) = false` is therefore the carry's state in EVERY ONE
of them.  This is the `n`-fold release, all of it: `∀ i < n`.

⚠⚠ **THIS CLAUSE SAID `pureOf dim g` UNTIL 2026-08-18, AND THAT WAS UNSATISFIABLE.**  The old
reading of "per branch" was "the output is pure, therefore exactly one branch carries weight" —
which is a fact about the OLD lowering, where the release destroyed its own outcome
(`MeasAdderState` §X4 refutes it for the shipped one).  ★ The mixture form is STRICTLY STRONGER:
it does not need the branches to collapse to one, it asserts the carry is clean in ALL of them.
That is what "the ancilla is returned" has to mean for a measured release.

**`A2` — OUTCOME-AVERAGED, i.e. THE CHANNEL.**  ∀ `ρ` whose RECORD SLOT `cb + (n − 1 − i)` starts at
`|0⟩`, written as `proj (cb + (n−1−i)) dim false * ρ = ρ`.  ★ `ρ` is otherwise arbitrary — not a
basis state, not a pure state, not even normalised — so this is a genuine channel claim and remains
strictly stronger than `A1`.

⚠⚠⚠ **THE SLOT INDEX WAS `cb + i` UNTIL 2026-08-20, AND AT THAT INDEX THIS CLAUSE WAS FALSE — NOT
MERELY UNPROVED.**  `gidneyMeasReverse` allocates record slots in TIME order and releases carry
`n−1` FIRST, so the cell that releases carry `i` writes slot `cb + (n − 1 − i)`
(`MeasAdderAncilla.cz_gidneyMeasReverse`; `GidneyPrograms.lean:268-284`).  The old clause
conditioned the conclusion on a slot the release of carry `i` NEVER TOUCHES, and
`MeasAdderAncilla` §8a exhibits the refuting configuration: `n = 2`, `dim = 8`, `cb = 6`, `i = 0`,
`ρ` the basis state reading `0` at slot `6` and `1` at slot `7`.  On a dirty slot the release
INVERTS — the outcome-`0` branch leaves the guard set and `X` drives the carry to `|1⟩` in all of
the weight — so the conclusion fails at every `i` with `2i ≠ n − 1`.  ⚠ A hypothesis about the
wrong wire is not a weaker hypothesis; it is a false theorem, and it made `measAdder_A` UNINHABITED
at every `W`-admitted point.  ⇒ `measAdder_A_holds` and `measAdderSpecProved` were WITHDRAWN from
`MeasAdderAncilla` §8a on 2026-08-19 and are restored there by this one-token repair.
★ It is the STRONGEST of the two repairs §8a offered: it assumes ONE slot clean rather than the
whole band, and it makes `A2` the one clause in this spec that PINS the record's slot allocation.
`MeasAdderAncilla.measAdder_A2_holds` discharges it verbatim, and
`measAdder_A2_slot_map_is_not_the_identity` is the compiled proof that the two index maps really do
disagree somewhere `W` admits.

⚠⚠⚠ **THE `∀ ρ` WITH *NO* PRECONDITION IS FALSE OF THE SHIPPED PROGRAM, 2026-08-18.**  It was true
while the lowering DISCARDED `Circ.measure`'s record index: the release measured the carry INTO
ITSELF, so its reset was conditioned on the very wire it reset and nothing about the input could
matter.  With a real record slot the reset is conditioned on the SLOT, and on a state whose slot
already reads `1` the write XORs back to `0`, the `cif` guard selects the OTHER branch, and the
carry ends at `|1⟩` in ALL of the weight — `MeasAdderAncilla.zeroAt_release_into`'s docstring is
the mechanism.  ⇒ the unguarded clause was an UNSATISFIABLE obligation of `measAdderSpec`, exactly
like the pure-state `S` and the unguarded depth line, and it is repaired the same way: by writing
down the language's own contract (RECORDS DEFAULT TO 0) instead of assuming it away.
`MeasAdderAncilla.measAdder_A2_precondition_holds_at_the_encoder` shows the hypothesis does not
empty the claim — the canonical input satisfies it at every `W`-admitted point.

★★★ **`A2` IS TRUE AND `S` AT THE SAME STRENGTH IS FALSE.**  A Z-basis measure-and-reset cleans the
wire perfectly and destroys the coherence perfectly.  So a proof of `A` — at ANY strength — is not
evidence for `S`, which is `SPEC_NORM.md` §3's reason for the category, demonstrated rather than
asserted.

Written as `proj ... * ρ_out * proj ...ᴴ = 0` (the shipped `BaseUCom.proj`, `DensitySem`'s own
projector): the outcome-1 component has zero weight.  `measAdder_A2_gives_zero_born_probability`
below turns that into the Born-rule reading, so the form cannot be dismissed as bookkeeping. -/
def measAdder_A (dim : Nat) (env : VarEnv) : Prop :=
  ∀ C : BaseCom dim, lowerProg dim env = some C →
    -- A1: per branch (one qubit content across every measurement outcome, after its fixup)
    (∀ (a b : Nat) (f : Nat → Bool), Encodes env a b f →
        ∃ g : Nat → Bool, c_eval C (pureOf dim f) = bandMix dim (cbOf env) (nOf env) g
          ∧ ∀ i, i < nOf env → g (carry_idx i) = false)
    -- A2: outcome-averaged (the channel), for EVERY input state clean at the slot the release
    --     of carry `i` ACTUALLY WRITES — `cb + (n − 1 − i)`, not `cb + i`
    ∧ (∀ (ρ : DensityMat dim) (i : Nat), i < nOf env →
        proj (cbOf env + (nOf env - 1 - i)) dim false * ρ = ρ →
          proj (carry_idx i) dim true * c_eval C ρ * (proj (carry_idx i) dim true)ᴴ = 0)

/-- **`A2` HAS THE PHYSICAL READING IT CLAIMS.**  From the projector clause, the Born probability of
reading `1` on carry `i` is exactly `0` — `CircBornRail.outcomeProb`, the repo's own definition, so
this is not a private notion of "clean".  Proved, unconditionally on the shape of `ρ`. -/
theorem measAdder_A2_gives_zero_born_probability {dim : Nat} (q : Nat) (ρ' : DensityMat dim)
    (h : proj q dim true * ρ' * (proj q dim true)ᴴ = 0) :
    outcomeProb dim ρ' q true = 0 := by
  show (Matrix.trace (proj q dim true * ρ' * (proj q dim true)ᴴ)).re = 0
  rw [h, Matrix.trace_zero, Complex.zero_re]

/-! ## §4. `R` — RESOURCE.  An independent path: nothing below mentions a state or a matrix. -/

/-- **★★★★★ `R` count: `n` TOFFOLI, `14n−6` CLIFFORD, `n` MEASUREMENT, `0` ROTATION, `7n` T — ∀ n ≥ 2.**

⚠★★ **`8n−6` → `14n−6` ON 2026-08-14 — A COST THAT LEGITIMATELY MOVED, NOT A WEAKENING.**  The
owner authorised correcting the PROGRAM: each carry release was a computational-basis `Circ.mz`
(`measure c c ⨾ cif c (X c)` — `meas 1`, `cliff 1`) and is now Gidney's X-basis measured
AND-uncompute `H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)` (`meas 1`, `cliff 7`;
`crzCost 0 = {cliff := 3}` because `CZ` is `H·CX·H`).  That is `+6` Clifford per cell and the
adder releases `n` carries, hence `+6n`.

★ **THE 2026-08-17 RECORD-SLOT CHANGE (`s = cb + i` instead of `s = c`) COSTS NOTHING**, and that
is measured, not argued: `Circ.costN?` prices `measure` and `cif` by constructor, not by index, so
all five columns are byte-identical before and after at `n ∈ {2,…,8}` and at
`cb ∈ {0,1,5,37}` (`#guard` §7).  ⚠ SINCE 2026-08-19 that sweep runs on the GADGET
`gidneyAddMeasured n cb`, not on `measAdder`: the program passes `3·n` and has no free `cb` left,
so the sweep is the only place the cost model's index-blindness is still observable.  ⇒ the fact is
unchanged and its WITNESS moved; `R_count` itself is no longer quantified over `cb`.

★ THE FOUR OTHER COLUMNS DO NOT MOVE: `t = 7n`, `toff = n`, `rot = 0`, `meas = n`.  The correction
is Clifford-only, so the papers' Toffoli headline is untouched — which is the check that the fix
is a fix and not a different circuit.  Re-derived and PINNED on the shipped object at
`n ∈ {2,3,5,8,16}` in `FormalRV/Shor/Program/GidneyPrograms.lean`, section "THE RE-DERIVED COST
COLUMN", with a per-cell attribution guard separating the `H` from the fixup.

★★ **THE `14n−6` IS NOW VERIFIED AT THIS OBJECT, 2026-08-15 — AND ON BOTH `R`-SIDE OBJECTS.**  It
was previously measured only on `inst gidneyGadgets` (the `costOf` object in `GidneyPrograms.lean`)
while this file states `R_count` on `Circ.pevalAt` and its `#guard`s measure `elabProg`, and the
blocker was that `FormalRV.QParam.Elab` did not compile.  That lane has landed.  Measured at
`n ∈ {2,…,8}`, on BOTH objects, agreeing everywhere:

`Circ.costN? 0 (E n) [] (elabProg (E n))`
  `= Circ.costN? 0 (E n) [] (Circ.pevalAt genv [] [] rFuel measAdder)`
  `= some { t := 7n, toff := n, cliff := 14n−6, rot := 0, meas := n }`

⇒ the `R_count` vector below is CONFIRMED, unchanged, on the corrected program — the X-basis release
cost exactly what this section predicted.  ⚠ `measAdder_R_same_object` is still an OPEN hypothesis of
`measAdderSpec` and this measurement does not discharge it: seven widths are an instantiation, not a
∀-parametric proof (`SPEC_NORM.md` rule 3).  What changed is that the obligation is now known to be
TRUE where it is checkable, rather than unrunnable.

★★ **AND THE DEPTH LINE BELOW IS RE-DERIVED: `12n−5` ASAP depth against `14n−6` operations**, no
longer `7n−4` / `10n−6`.  Measured at `n ∈ {2,3,4,5,6}`; see `measAdder_R_depth`'s own docstring for
the table, and for the separate finding that the OLD docstring's attribution of the depth saving to a
collapsed `finalCxCascade` was false (maximum layer width is 2, never `n`).

⚠ **AN EARLIER DRAFT OF `SPECS.md` §3 SAID `n−1` TOFFOLI AND `n−1` ANCILLAS.  BOTH WERE WRONG FOR
THIS PROGRAM**, and §3 has since been corrected to match this file (`SPEC_NORM.md` rule 6 — the
spec file wins), so this paragraph is now a RECORD of the correction, not a live disagreement.  Our
`gidneyAddMeasured n` spends a Toffoli on the final carry and then throws it away, so it is `n`
Toffoli over `n` carry ancillas — the repo says so itself at `Gidney2025PaperCost.lean:275`: "Our
`gidneyAddMeasured n`: `n` Toffoli.  The paper's `n − 1` drops the final carry."  §3's headline
survives intact: `n` is HALF the reversible Gidney adder's `2n`, which is the paper's claim.

⚠ That draft's "expected `(n−1)/2` fixup Cliffords" was wrong twice over: there are `n` fixups, not
`(n−1)/2`, and they are counted unconditionally — `Circ.costN?` costs a `cif` body at face value,
so the count is a WORST case, not an expectation.  `Cost` has no probabilistic field and inventing
one would be a second cost model.  §3 now records the line as WITHDRAWN.

Stated on the SYMBOLIC cost, ∀ n ≥ 2 — not measured at one size.  Via `GadgetSpec.R_holds_at_every_env`
this delivers `Circ.costN?` at every environment, from `costSymN_sound`, with nothing elaborated.

⚠ **IT USED TO READ `∀ n cb`, AND SINCE 2026-08-19 THE `∀ cb` IS GONE — BECAUSE IT WAS
DECORATION.**  History, because the reason it existed matters: the first draft pinned `cb := 0`,
which is the "clause only ever instantiated at a permissive constant" smell, and it was widened to
`∀ cb` while `cb` was a genuine top-level parameter of the program.  `cb` has now left `params`
(`cbOf`), so the program does not read the environment slot `"cb"` at all.

MEASURED: `elabAt genv [] 24 [("n", n)] measAdder` and `elabAt genv [] 24 [("n", n), ("cb", 37)]
measAdder` are the SAME TERM at `n = 1, 2, 3, 4`.  ⇒ `∀ cb, P [("n",n),("cb",cb)]` with `P` blind
to the binding is literally `∀ cb, P [("n",n)]` — a quantifier over a variable nothing reads.  It
COMPILES and it is TRUE; it is simply not a fact, and this file's own `R` docstring polices exactly
that shape.  It is removed rather than kept, and the cost-independence evidence it used to carry is
MOVED, not dropped: `#guard` §7 now sweeps `cb ∈ {0, 1, 5, 37}` on the GADGET
`gidneyAddMeasured n cb`, where `cb` is still a real caller-supplied parameter and the sweep
measures something.

⚠ CONSEQUENCE FOR THE COLUMN: `MeasAdderResource.lean`'s proof of this Prop introduces `n cb hn`
and instantiates at `[("n", n), ("cb", cb)]`; it must follow. -/
def measAdder_R_count (ce : CostExpr) : Prop :=
  ∀ n : Nat, 2 ≤ n →
    ce.eval [("n", n)] []
      = { t := 7 * n, toff := n, cliff := 14 * n - 6, rot := 0, meas := n }

/-- **★★★★★ `R` depth: EXACTLY `12n − 5`, AGAINST `14n − 6` OPERATIONS — ∀ n ≥ 2.**

An earlier draft of `SPECS.md` §3 said "depth: `O(n)`" (§3 now carries the exact figure, corrected
against this file).  At `14n−6` operations, `O(n)` is not a parallelism claim at all — it is implied
by the count and cannot fail.  So it is sharpened to the exact ASAP depth of the shipped scheduler
(`FormalRV.QParam.ExH.circDepth`, the same object `qft_R_depth` (`ExH_QFT.lean:1265`) is stated on),
and the operation count is carried alongside so that `depth < count` is visible and falsifiable.

⚠⚠⚠ **RE-DERIVED 2026-08-15.  THE PREVIOUS FIGURES (`7n−4` DEPTH, `10n−6` OPERATIONS) WERE WRONG,
AND THIS FILE SAID SO.**  §4's header flagged them as "STALE AND NOT RE-DERIVED … left
WRONG-AND-FLAGGED rather than replaced by a guess", because `ExH.circDepth` could not be run while a
concurrent lane held `FormalRV.QParam.Elab` red.  That lane has landed.  Measured on the real
elaborate, at `elabFuel = 24` (⚠ the old `16` under-elaborated everything from `n = 3` up, so the
old figures were not merely stale — they were measured on a DIFFERENT TERM):

| `n` | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| `circDepth` | 19 | 31 | 43 | 55 | 67 |
| `opWires.length` | 22 | 36 | 50 | 64 | 78 |

`12n−5` and `14n−6` at all five.  Both moved by exactly `5n−1` and `4n`: the X-basis release adds
four operations per cell over `Circ.mz` (`+4n` operations), and the `+5n−1` on depth is those four
plus the serialisation they force.

⚠⚠ **AND THE OLD DOCSTRING'S ATTRIBUTION OF THE SAVING WAS FALSE, INDEPENDENTLY OF THE NUMBERS.**
It said the `count − depth` gap "is the `finalCxCascade`, whose `n` CNOTs act on pairwise-disjoint
wire pairs `(3i, 3i+1)` and therefore schedule into one layer".  A layer holding the cascade would
have WIDTH `n`.  The measured ASAP histogram has **maximum layer width 2 at every width**: at
`n = 3`, 31 layers of which 5 hold two operations; at `n = 4`, 43 layers of which 7 hold two.  In
general exactly `2n−1` layers hold two operations — `n` in the forward sweep and `n−1` in the
measured reverse sweep — and every other layer holds exactly one.  `(14n−6) − (12n−5) = 2n−1`, which
is the whole of the gap and leaves nothing for a collapsed cascade.  The cascade's CNOTs do NOT
share a layer, because the carry chain releases their wires at staggered ticks.

⇒ The honest reading of this line is that `measAdder` is **essentially sequential**: the ASAP
schedule buys `2n−1` ticks out of `14n−6` operations and never runs three gates at once.

⚠ **THE VACUITY GUARD IS PART OF THE OBLIGATION.**  `circDepth` is built on
`Layering.supportsOf = (opSupports …).getD []`, so on a program it cannot analyse it returns depth
`0` — a green number for an unanalysed circuit.  The `isSome` clause makes that impossible here;
`#guard` §7 shows the guard is not free (the un-elaborated `measAdder` fails it). -/
-- ★★★ 2026-08-18 — THE DEPTH CONJUNCT'S `cbOf env % 2 = 0` GUARD IS GONE, AND IT IS GONE BECAUSE
-- `W` NOW IMPLIES THE CONDITION THE SCHEDULE ACTUALLY NEEDS.
--
-- `Layering.opSupports` puts qubits and RECORD SLOTS in ONE index space, so at an ALIASING record
-- base a slot lands on a data wire, the ASAP walk serialises against it, and the depth GROWS:
--
-- ⚠⚠⚠ THE TABLE THAT USED TO SIT HERE IS **RE-MEASURED, 2026-08-19**, AND EVERY ROW MOVED.  It
-- read `n = 2: 19 20 19 20 19 19 / n = 3: 31 32 31 33 31 32 / n = 4: 43 44 43 45 43 45` and was
-- taken on `elabProg [("n",n),("cb",cb)]` — an object that no longer exists, at bases the program
-- can no longer be in, AND under the old cell-index slot allocation.  The reverse pass now
-- allocates in TIME order, which redistributes the aliases entirely.
--
-- MEASURED (`ExH.circDepth`, on `gidneyAddMeasured n cb` at LITERAL `cb` — the only object with a
-- free record base left — rows `n`, cols `cb = 0..7`; `12n−5` is the aliasing-free value):
--     n = 2:  19  19  20  19  20  19  19  19        12n-5 = 19   (cb = 8..11: 19 19 19 19)
--     n = 3:  31  32  31  32  31  32  31  32        12n-5 = 31   (cb = 8..11: 31 31 31 31)
--     n = 4:  44  43  44  43  44  43   -   -        12n-5 = 43
-- and on the SHIPPED PROGRAM, which passes `cb = 3n`: depth 19 / 31 / 43 at `n = 2, 3, 4`, i.e.
-- `12n−5` at every width — so the base the program actually uses is an aliasing-free one.
--
-- ⚠⚠ **TWO CLAIMS THAT USED TO STAND HERE ARE REFUTED BY THAT TABLE, AND BOTH ARE RECORDED RATHER
-- THAN QUIETLY DROPPED.**
--   (i) "EVERY ONE OF THOSE ALIASES NEEDS `cb < 2n`."  FALSE: at `n = 3`, `cb = 7` the depth is
--       `32`, and `7 ≥ 2n = 6`.  The old claim was never tested past `cb = 5`.  The condition the
--       aliases actually obey is `cb < 3n` — the record band overlapping the QUBIT band, which is
--       what SEPARATION says and what `cbOf = 3n` delivers with zero slack.
--       ⇒ `MeasAdderDepth.measAdder_RecSep_of_high`, which asks only for `2 * nOf env ≤ cbOf env`,
--       is asking for LESS than the schedule needs.  That is a defect in the sibling file, not
--       here; it is reported, not reached across into.
--  (ii) "`cb % 2 = 0` excludes the aliases by accident of their parity."  FALSE in the opposite
--       direction now: at `n = 4` the aliasing bases in `0..5` are exactly the EVEN ones, so the
--       deleted parity guard would today SELECT the bad bases rather than exclude them.  Which is
--       a stronger reason to have deleted it than the one originally given.
--
-- ⇒ THE PARITY GUARD WAS A SECOND MECHANISM FOR A FACT `W` NOW STATES, and `SPEC_NORM.md`'s
-- one-canonical-path rule says to delete it rather than keep both.  `MeasAdderDepth`'s
-- `measAdder_R_depth_old_W_is_false` keeps the refutation of the UNGUARDED form under the OLD `W`,
-- so removing the guard is visibly a consequence of strengthening `W` and not a weakening here.
--
-- ★ THE OTHER TWO CONJUNCTS ARE UNCONDITIONAL, and that is worth stating: the walk SUCCEEDS at
-- every `cb` (so the vacuity guard below is never the thing that fails), and the operation COUNT is
-- `cb`-blind — RE-MEASURED on the gadget at `cb = 0..5`, `n = 2, 3`: 22 and 36 throughout, and 22 /
-- 36 / 50 on the program at `n = 2, 3, 4`.  Only the LAYERING moves.
def measAdder_R_depth : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    (opSupports env [] 0 [] [] (elabProg env)).isSome = true
      ∧ circDepth env [] (elabProg env) = 12 * nOf env - 5
      ∧ (opWires env [] (elabProg env)).length = 14 * nOf env - 6

/-- **★★★★★ `R` space: THE FOOTPRINT IS EXACTLY `[0, 3n)` — `2n` operand wires and `n` CARRY
ANCILLAS, ∀ n ≥ 2.**

⚠ **THIS LINE WAS MISSING FROM THE FIRST DRAFT.**  `SPEC_NORM.md`'s `R` format is
`count | depth | space`, and `SPECS.md` §3 carries "space: `n` ancillas, all released mid-circuit".
A missing line is a defect by the norm's own opening rule, so it is stated here rather than left in
prose.  ⚠ `GadgetSpec` has no `R_space` field; this Prop is carried in the `R_depth` SLOT as a named
conjunct (see `measAdderSpec`) so that it cannot be dropped.

**TWO-SIDED ON PURPOSE.**  The upper bound alone (`every wire < 3n`) is satisfied by a gadget that
touches ONE wire — the classic permissive-constant shape.  The lower bound (`every w < 3n IS
touched`) is what makes "`3n` qubits" a claim: a recycling variant that reused a single carry wire
would use `2n + 1` and falsify it.  Together they say the `W` band bound `3n ≤ dim` is TIGHT.

**WHICH OF THEM ARE ANCILLAS, AND THAT THEY ARE RELEASED, IS NOT RESTATED HERE.**  The `n` carries
`carry_idx i = 3i+2` are borrowed and returned; that is `measAdder_A`, cited, not copied
(`SPEC_NORM.md` rule 4).  This line is about SPACE — how many wires, and whether the count is tight.

⚠ REUSE, honestly: there is NONE.  The `n` carries are `n` distinct wires, one per bit position, all
live simultaneously across the forward sweep.  The measured release buys Toffolis (`n` instead of
`2n`), not space.  The lower bound above is exactly what forbids reading a space saving into `R`.

⚠⚠⚠ **RESTATED 2026-08-17 — THE PREVIOUS STATEMENT WAS *FALSE*, AND NOT BY A LITTLE.**  It read

  `(∀ w ∈ Circ.wires env [] (elabProg env), w < 3 * nOf env) ∧ (∀ w < 3n, w ∈ Circ.wires …)`

and `Circ.wires` MERGES qubit indices and classical record slots into one list
(`GateLang.lean:1239/1311-1316` says so in its own docstring: "⚠ THIS COUNTS CLASSICAL SLOTS AS
WIRES").  That was harmless while the release was `measure c c` — the record index was DISCARDED by
the lowering, so the cell aliased the outcome onto the carry wire it was about to reset, and every
"wire" really was in `[0, 3n)`.  The lowering now honours `Circ.measure`'s record index and the
cells write slot `cb + i`, so **at `cb = 37`, `n = 2` the old first conjunct is refuted by
`37 ∈ Circ.wires`** (measured) — and `measAdder_W` never constrains `cb`, so the old Prop was false
at points the record admits.  ⇒ the obligation was UNSATISFIABLE, which would have made
`measAdderSpec` unbuildable rather than merely unproved.

**THE REPAIR IS A SPLIT, NOT A WEAKENING.**  The two index spaces are separated and BOTH are
pinned two-sidedly, so the statement is strictly more informative than the one it replaces:
* `Circ.qubitWires` — the QUBIT footprint is exactly `[0, 3n)`.  Measured two-sidedly on the
  program at `n ∈ {2,…,8}`, and — since 2026-08-19, when the program stopped having a free `cb` —
  its INDEPENDENCE of the record base is measured on the gadget at `cb ∈ {0,1,5,37}`;
* `Circ.measSlots` (`Elaborate.lean:63`) — the RECORD footprint is exactly `[cb, cb+n)`, and its
  LENGTH is `n`, i.e. `n` writes for `n` slots.  ★ The length clause is not decoration: records
  start at `0` and a write is an XOR, so a slot written twice is a defect, and at `n = 1` this
  program writes slot `cb` TWICE (`measAdder_slots_at_width_one`, §5c).  The length clause is what
  makes `2 ≤ n` load-bearing on the record column too. -/
def measAdder_R_space : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    -- the QUBIT band, two-sided
    (∀ w ∈ Circ.qubitWires env [] (elabProg env), w < 3 * nOf env)
      ∧ (∀ w, w < 3 * nOf env → w ∈ Circ.qubitWires env [] (elabProg env))
    -- the RECORD band, two-sided, plus write-once
      ∧ (Circ.measSlots (elabProg env) env []).length = nOf env
      ∧ (∀ s ∈ Circ.measSlots (elabProg env) env [],
          cbOf env ≤ s ∧ s < cbOf env + nOf env)
      ∧ (∀ k, k < nOf env → cbOf env + k ∈ Circ.measSlots (elabProg env) env [])

/-- **⚠★★★★★ THE COUNT AND THE DEPTH ARE ABOUT THE SAME CIRCUIT.**

`measAdder_R_count` is a statement about `Circ.pevalAt genv [] [] rFuel measAdder` — loops SYMBOLIC,
nothing elaborated, which is the whole reason the `R` path exists separately.  `measAdder_R_depth` is
a statement about `elabProg` — loops UNROLLED — because `Layering.opSupports` unrolls `forRange` at
`hi.eval env aenv` and the repo ships no loop-preserving depth analyser.

⇒ **Without this obligation, "`8n−6` Cliffords" and "depth `7n−4`" are claims about two different
objects and nothing in the file relates them.**  That is the shape of a content-free `R` line: each
half is true, and their conjunction says nothing about any single circuit.  Stated as an equality of
the shipped concrete cost on the two objects, ∀-parametric, at every `W`-admitted point.

⚠ This is also the honest place to record that the depth line goes THROUGH `elabAt`, contrary to the
`R`-path discipline in `Norm.lean`'s header.  It is not repairable inside `FormalRV/QParamSpec/`: the fix is a
symbolic `opSupports`, and `FormalRV/` is frozen. -/
def measAdder_R_same_object : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    Circ.costN? 0 env [] (elabProg env)
      = Circ.costN? 0 env [] (Circ.pevalAt genv [] [] rFuel measAdder)

/-! ## §5. `N` — NON-VACUITY.  A state the gadget MOVES, and a named configuration where it is FALSE. -/

/-- **`N` moves.**  At every `W`-admitted point, `1 + 1 = 2` moves target wire 1 from `0` to `1`.
Attributable: the input bit is exhibited alongside the output bit, so this cannot be satisfied by a
gadget that does nothing.  ∀-parametric — `n` is abstract; only the operands are named.

⚠ 2026-08-18: the output density is `bandMix dim cb n g`, tracking `measAdder_S` — this Prop is an
INSTANCE of `S` (`MeasAdderSpace.measAdder_N_moves_of_S`), so leaving it on `pureOf` would have made
the derivation impossible AND left an unsatisfiable field behind.  The moved bit `g (target 1)` is
the same in every branch, which is the point. -/
def measAdder_N_moves : Prop :=
  ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    ∃ (C : BaseCom dim) (g : Nat → Bool),
      lowerProg dim env = some C
        ∧ c_eval C (pureOf dim (adder_input_F (nOf env) 1 1))
            = bandMix dim (cbOf env) (nOf env) g
        ∧ adder_input_F (nOf env) 1 1 (target_idx 1) = false
        ∧ g (target_idx 1) = true

/-- The first named falsifying configuration's environment: `n = 2`, `dim = 6`.

⚠⚠ **2026-08-19 — THE `("cb", 0)` BINDING IS GONE, AND ITS DEPARTURE IS NOT COSMETIC.**  It was
DEAD (measured: the elaborate is bit-identical with and without it), so keeping it would have made
this environment look like the `cb = 0` ALIASING configuration while actually being the `cb = 3n`
one.  There is no `cb = 0` configuration of `measAdder` any more: `cbOf env2 = 6`.
⇒ every claim below that named `env2` as "the base that collides with the data band" has LOST ITS
SUBJECT.  See `measAdder_coherence_at_n2` for what that does to the one Prop stated here, and the
handoff notes for `MeasAdderState.measAdder_record_band_collides_at_env2`, which is now FALSE at
this environment and belongs on a raw `gidneyAddMeasured(2, 0)` call. -/
def env2 : VarEnv := [("n", 2)]

/-- The second named falsifying configuration's environment: `n = 1` — the width `W` excludes.

⚠ 2026-08-19: `("cb", 0)` removed, same reason as `env2`.  `cbOf envOne = 3`.  MEASURED that all
five `measAdder_N_false_at` limbs keep their numbers across the move (cost
`{t := 7, toff := 1, cliff := 17, meas := 2}`, depth `15`, ops `16`, qubit footprint `[0, 4]`,
`measSlots` length `2`); only the SLOT ADDRESSES move, from `[0, 0]` to `[3, 3]`. -/
def envOne : VarEnv := [("n", 1)]

/-! ### §5a. THE TWO RETIRED FALSIFIERS — RELABELLED AS POSITIVE PROPERTIES (BELIEVED TRUE, OPEN)

⚠⚠ **THE `N_false_at` THAT SHIPPED UNTIL 2026-08-16 WAS UNREFUTABLE, AND THAT IS A SPEC DEFECT,
NOT A PROOF GAP.**  It was the disjunction `_coherence ∨ _width_one` and BOTH limbs are believed
TRUE of the shipped program, so `¬(A ∨ B)` could not be proved.  Nothing is deleted: both Props
survive below under honest names, `measAdder_N_retired` still carries their disjunction, and §5b
re-derives the `N` line from configurations that are actually false.

* **`measAdder_coherence_at_n2` (was `measAdder_N_false_at_coherence`).**  Written as a falsifier
  for the SUPERSEDED computational-basis release (`Circ.mz`), where
  `GE2021AdderWeldObstruction.meas_annihilates_disagreeing_offdiagonal` sends a disagreeing
  off-diagonal to `0`.  The owner-authorised X-basis correction —
  `H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)`, Gidney's measured AND-uncompute —
  exists precisely to KEEP that off-diagonal, and the cited lemma is a Z-basis fact that no longer
  applies to the shipped cells.  The old `measAdder_N_false_at` docstring said so itself ("with an
  X-basis release and its `CZ` fixup … the same equation would HOLD") and then kept the equation
  as a falsifier anyway.  ⇒ RELABELLED: believed TRUE, OPEN.
* **`measAdder_S_at_width_one` (was `measAdder_N_false_at_width_one`).**  Its ONE surviving route
  is REFUTED, compiled, in `FormalRV/QParamSpec/MeasAdderSpace.lean` §N1/§N3.  The route read: "at
  `dim = 3` or `4` the program writes wires `3`/`4` and `pad_u` off the register is the ZERO
  matrix".  But `pad_ctrl dim m n M = pad_u dim m proj0 + pad_u dim m proj1 * pad_u dim n M`, so an
  out-of-band TARGET kills only the SECOND summand: `measAdder_cx24_at_dim3_is_proj0` proves
  `uc_eval (CNOT 2 4 : BaseUCom 3) = pad_u 3 2 proj0`, a PROJECTOR, and
  `cx_out_of_band_channel_is_identity` proves it is the IDENTITY on the state the program is
  actually in there (carry wire `2` has just been released to `|0⟩`).  ⇒ RELABELLED: believed
  TRUE, OPEN.

⇒ The honest record is that these two are configurations the program SATISFIES.  Keeping them as
falsifiers would have kept `N_refuted` unprovable, and dropping them silently would have hidden a
change of spec CONTENT; they are therefore kept, renamed, and re-polarised. -/

/-- ★ **POSITIVE PROPERTY, BELIEVED TRUE, OPEN — WAS `measAdder_N_false_at_coherence`.**

The superposition reading of `S` at `n = 2`, `dim = 6`, operands `(2,2)` (ket) and `(0,0)` (bra):
the channel carries `|in₁⟩⟨in₂|` to `|out₁⟩⟨out₂|`, i.e. it acts on a superposition of the two
inputs the way it acts on each.  That is what "the adder is correct" means for an adder used
inside Shor, and it is exactly what `measAdder_S` does NOT say.

⚠ **IT IS NOT A FALSIFIER OF THE SHIPPED PROGRAM.**  Both branches satisfy the ANDN invariant
`c = r ∧ ¬t` at every release (see `measAdder_N_false_at_coherence_width_one` for the release-cell
algebra), so the X-basis release's outcome-`1` sign `(-1)^(c ⊕ r∧¬t)` is `+1` on BOTH sides of the
outer product and the two measurement branches ADD instead of cancelling.  That is what Gidney's
fixup is for.  ⚠ OPEN — this file does not PROVE it; proving it is `hS` at channel strength, which
`N` does not owe.

⚠ OPERAND ORDER IS LEFT AS DRAFTED, so a lane re-opening the Z-basis question need not re-derive
it: `(2,2)` reads `1` on `carry_idx 1` at its release and `(0,0)` reads `0`, and the retired
mechanism wanted `true` on the KET.  (`#guard` §7 measures both read-offs.)

⚠ Its right-hand side is `adder_input_F n a ((a+b) % 2^n)` on each side of the outer product: the
encoder REUSED as the ideal output, since `adder_input_F` puts the value on the target wires and
`false` on the carries.

⚠⚠⚠ **2026-08-19 — `dim = 6` NO LONGER CONTAINS THE RECORD BAND, AND THE STATEMENT IS LEFT AS IT
IS RATHER THAN QUIETLY MOVED.**  `cbOf env2` was `0` and is now `6`, so the two record writes land
at wires `6` and `7` of a `BaseCom 6`.  `Circ.toBaseCom`'s `.measure` arm does not range-check its
record index (`GateLangLower.lean:108`), so `lowerProg 6 env2` is still `some C` — the writes are
simply off the register.  TWO consequences, both stated instead of patched:
* `dim = 6` is NOT a `measAdder_W`-admitted point any more (`W` asks `cbOf + nOf ≤ dim`, i.e.
  `8 ≤ dim`).  This Prop never hypothesised `W`, so nothing became vacuous — it became a claim
  about a lowering whose record writes fall outside `dim`.
* independently of that, the right-hand side is a PURE outer product with no record content, which
  is the same shape defect `measAdder_S` had before `bandMix` replaced its `pureOf`.  So as
  written this Prop is now believed **FALSE**, not "believed TRUE, OPEN" — its `dim`, its
  right-hand side, or both, would have to move.
⇒ NOT REPAIRED HERE.  It is RETIRED and OPEN, its operands and branch orientation are the record
of a decision, and choosing a new `dim` and a new right-hand side is a spec change that needs the
owner rather than a lane fixing a base.  The `#guard`s in §7 that read its two branches off the
record ARE repaired (the address moved to `3n + 0`), because they are measurements. -/
def measAdder_coherence_at_n2 : Prop :=
  ∀ C : BaseCom 6, lowerProg 6 env2 = some C →
    c_eval C (outerOf 6 (adder_input_F 2 2 2) (adder_input_F 2 0 0))
      = outerOf 6 (adder_input_F 2 2 0) (adder_input_F 2 0 0)

/-- ★ **POSITIVE PROPERTY, BELIEVED TRUE, OPEN — WAS `measAdder_N_false_at_width_one`.**

`measAdder_S` at `n = 1`, with `W` weakened to its BAND clause alone (`3 * nOf envOne ≤ dim`, i.e.
`3 ≤ dim`).  `measAdder_W` may NOT appear here: `2 ≤ 1` is false, the hypothesis would be
unsatisfiable and the whole statement vacuously TRUE.

⚠ **IT IS NOT A FALSIFIER.**  ON BASIS STATES the `n = 1` object IS a correct one-bit adder, and
the frame clause survives too.  Reading `measAdder_n_one_is_degenerate`'s transcribed term:
* `CCX 0 1 2` then `CX 0 1` leave `(r, t, c) = (a, a ⊕ b, a ∧ b)`, and `a ∧ b = a ∧ ¬(a ⊕ b)`, so
  the ANDN invariant holds at the FIRST release; that release returns the carry to `|0⟩` and, on a
  basis input, leaves a PURE state;
* the two out-of-band writes `CX 2 4` and `CX 2 3` then fire with CONTROL wire `2` equal to `0`,
  so they are the identity at EVERY `dim` — at `dim ≤ 4` because the emitted operator is
  `pad_u dim 2 proj0` (`MeasAdderSpace.measAdder_cx24_at_dim3_is_proj0`,
  `cx_out_of_band_channel_is_identity`), and at `dim ≥ 5` because a `CX` with a `|0⟩` control is
  the identity.  ⇒ the frame clause `∀ k, 3 ≤ k → g k = f k` HOLDS;
* the SECOND release then runs on `(r, t, c) = (a, a ⊕ b, 0)`, a DIAGONAL input, so its two
  outcome branches add to weight `1` and the output is still `pureOf dim g`.
⇒ `gidney_read_val 1 g = a` and `gidney_target_val 1 g = (a + b) % 2`.  ⚠ OPEN — this file does
not prove it; proving it is `hS` at `n = 1`.

★ **WHAT IS ACTUALLY WRONG AT `n = 1` IS THE `R` COLUMN AND THE COHERENCE, NOT THE VALUE.**  §5b's
`measAdder_N_false_at` is re-derived on the `R` column, where the degeneracy is PROVED; the
coherence failure is stated — and left OPEN — at `measAdder_N_false_at_coherence_width_one`.

⚠⚠ **2026-08-19 — THE WEAKENED BAND CLAUSE `3 * nOf envOne ≤ dim` NO LONGER COVERS THE RECORD.**
`cbOf envOne = 3`, so at `dim = 3` — the smallest `dim` this Prop admits — the single record slot
is off the register and both releases write and read outside it, which voids the third bullet's
"the SECOND release then runs on a DIAGONAL input" reading at that `dim`.  The clause is LEFT AS
DRAFTED: it is the band clause `W` names, `measAdder_S` at `n = 1` is a RETIRED, OPEN property, and
the honest containment clause here would be `cbOf envOne + nOf envOne ≤ dim` (`4 ≤ dim`) — a change
of the configuration this Prop names, which is the owner's call and not a lane's.  Recorded, not
repaired.  ⚠ Note the interaction with `MeasAdderSpace`'s `measAdder_cx24_at_dim3_is_proj0`, which
is deliberately at `dim = 3`: that theorem is about the QUBIT write `CX 2 4` and is unaffected. -/
def measAdder_S_at_width_one : Prop :=
  ∀ (dim : Nat) (C : BaseCom dim), 3 * nOf envOne ≤ dim →
    lowerProg dim envOne = some C → measAdder_S dim envOne C

/-- ⚠ **THE RETIRED `N_false_at`, KEPT VERBATIM.**  This is the disjunction the record carried
until 2026-08-16.  It is NOT the record's `N_false_at` any more and there is NO theorem refuting
it — both limbs are believed TRUE (§5a).  It is kept so that the retirement is a visible change of
spec CONTENT rather than a deletion, and so that a lane that later PROVES either limb can point at
the object the old field named. -/
def measAdder_N_retired : Prop :=
  measAdder_coherence_at_n2 ∨ measAdder_S_at_width_one

/-- ⚠★★★★★ **A NEW LIVE FALSIFIER CANDIDATE — COHERENCE FAILS AT `n = 1`.  STATED, NOT PROVED.**

The equation below is the superposition reading of `S` at `n = 1`, `dim = 3`, ket `(a,b) = (1,1)`,
bra `(0,0)`.  ★ It is believed FALSE, and the mechanism is the SECOND release.

**THE RELEASE CELL, AS AN ALGEBRAIC RULE.**  Write the X-basis release on `(r, t, c)`:
`H c ⨾ measure c s ⨾ cif s ((X t ⨾ CZ r t ⨾ X t) ⨾ X c)`.  The `cif` body is diagonal: it
multiplies `|r, t⟩` by `(-1)^(r ∧ ¬t)` and returns the carry to `|0⟩`.  On the off-diagonal
`|r₁,t₁,c₁⟩⟨r₂,t₂,c₂|` the `H`, the dephasing at `measure`, and the fixup give

  `½ · [1 + (-1)^(c₁ ⊕ c₂ ⊕ (r₁ ∧ ¬t₁) ⊕ (r₂ ∧ ¬t₂))] · |r₁,t₁,0⟩⟨r₂,t₂,0|`.

⇒ the release is COHERENT exactly when the two branches AGREE on `c ⊕ (r ∧ ¬t)`, and ANNIHILATES
the off-diagonal when they disagree.  Both branches satisfying the ANDN invariant `c = r ∧ ¬t` is
the sufficient condition, and it is what holds at every release of every `n ≥ 2` instance.

**AT `n = 1` THE INVARIANT BREAKS AT THE SECOND RELEASE.**  The single carry is released TWICE —
`gidneyMeasLastRev 0` and `gidneyMeasFirstRev` are the same cell at `n = 1`, and
`measAdder_n_one_is_degenerate` shows both `measure 2`s in the transcribed term.  The FIRST
release respects the invariant and clears wire `2` to `|0⟩`.  At the SECOND release the state is
`(r, t, c) = (1, 0, 0)` on the ket and `(0, 0, 0)` on the bra, so `c ⊕ (r ∧ ¬t)` is `1` on the ket
and `0` on the bra: the fixup signs are `−1` and `+1`, and the off-diagonal is ANNIHILATED.
⇒ the left-hand side below should be `0` while the right-hand side is a nonzero outer product of
basis vectors, so the claim is FALSE — which is what a live `N` disjunct needs.

⚠⚠ **AND IT IS DELIBERATELY *NOT* A LIMB OF `measAdder_N_false_at`, BECAUSE IT IS NOT PROVED.**
Refuting it means pushing `c_eval` through a `CCX`, a `CX`, two `H`s, two `measure`s, two `cif`s
and a `CZ` on an `8 × 8` complex matrix.  An argued refutation is not a refutation; an unproved
limb inside `N_false_at` would make `N_refuted` unprovable AGAIN, which is the exact defect §5a
is repairing.  ⇒ NAMED, OPEN, and OWED.

⚠ NAMING: the shape was proposed as `measAdder_coherence_fails_at_width_one`, which reads as the
negation of what the Prop says.  `N_false_at`'s convention is that the Prop is the CLAIM and a
theorem is its refutation, so the name follows the convention and the polarity lives here.

⚠⚠ **2026-08-19 — AND THE MECHANISM ABOVE IS STATED AT A `dim` THAT NO LONGER HOLDS THE SLOT.**
The record base is `cbOf envOne = 3`, so at `dim = 3` the slot both releases write is off the
register: the `cif` guard reads a wire outside the `BaseCom 3`, and the sign argument above — which
is entirely about the FIXUP firing — cannot be run there as written.  ⇒ the Prop is still NAMED,
OPEN and OWED, but the `dim = 3` in it is now part of what is owed.  Left as drafted for the same
reason as `measAdder_S_at_width_one`: moving a named configuration's `dim` is a spec change. -/
def measAdder_N_false_at_coherence_width_one : Prop :=
  ∀ C : BaseCom 3, lowerProg 3 envOne = some C →
    c_eval C (outerOf 3 (adder_input_F 1 1 1) (adder_input_F 1 0 0))
      = outerOf 3 (adder_input_F 1 1 0) (adder_input_F 1 0 0)

/-! ### §5b. THE REPAIRED `N_false_at` — FOUR CONFIGURATIONS, ALL FOUR PROVED FALSE IN §5c -/

/-- The `R`-space QUBIT line at `n = 1`: "every qubit the program touches is `< 3n`".

⚠ RESTATED 2026-08-17 from `Circ.wires` to `Circ.qubitWires`, to MIRROR the repaired
`measAdder_R_space`.  Stating it on the merged `Circ.wires` would have made the `N` limb a claim
about a different analysis than the `R` line it is supposed to falsify.
⚠ THE OLD JUSTIFICATION FOR "no refutation is lost" WAS "`cb = 0` puts the record slots inside the
band anyway", AND SINCE 2026-08-19 THAT IS FALSE: `cbOf envOne = 3`, which is OUTSIDE `[0, 3·1)`.
Nothing is lost anyway, and for a better reason — MEASURED, the QUBIT footprint at `n = 1` is
`[0, 1, 2, 3, 4]`, so wire `4` refutes the limb on `Circ.qubitWires` with no help from the record
at all (`measAdder_wires_at_width_one_escape`). -/
def measAdder_N_false_at_width_one_space : Prop :=
  ∀ w ∈ Circ.qubitWires envOne [] (elabProg envOne), w < 3 * nOf envOne

/-- ★ **NEW LIMB, 2026-08-17 — THE `R`-space RECORD line at `n = 1`**: "`n` writes for `n` slots".

This limb did not and COULD NOT exist before the lowering honoured `Circ.measure`'s record index:
while the release was `measure c c`, every outcome was aliased onto its own carry wire and the
record column had nothing to say.  ⚠ THE ALLOCATION REVERSED ON 2026-08-19: `gidneyMeasReverse`
now hands `gidneyMeasLastRev (n−1)` the slot `cb` and `gidneyMeasFirstRev` the slot `cb + n − 1`
(it used to be the other way round), because slots are allocated in TIME order.  At `n = 1` those
are THE SAME SLOT either way, so the single record cell is written TWICE and this limb is
INDIFFERENT to the reversal — which is worth saying, since nothing else about it is.  Records start at `0` and a write is an XOR, so a double write is not a
harmless duplicate — it XORs the two outcomes together and the second `cif` reads the XOR.
⇒ the `n = 1` release degeneracy, which used to be visible only as "two `measure 2`s in the term",
is now a MEASURABLE violation of the record discipline. -/
def measAdder_N_false_at_width_one_slots : Prop :=
  (Circ.measSlots (elabProg envOne) envOne []).length = nOf envOne

/-- **★★★★★★ `N` false at — THE REPAIRED FIELD, 2026-08-16; A FIFTH LIMB ADDED 2026-08-17.**

`n = 1` is the named configuration, and the five clauses are the `R` column's lines AT that
configuration — count, ASAP depth, operation count, the qubit-space line and the record-space
line.  A DISJUNCTION, so `N_refuted : ¬(A ∨ B ∨ C ∨ D ∨ E)` forces all five; a conjunction would
have been satisfiable by refuting whichever limb is cheapest.

★ **EVERY LIMB IS ATTRIBUTABLE TO THE `n = 1` DEGENERACY AND TO NOTHING ELSE.**  At `n = 1` the
forward loop has zero trips, both incoming-carry truncation guards fire `skip`, and the single
carry is released TWICE.  So `meas = 2` against `toff = 1` — the "one release per Toffoli"
invariant that every `n ≥ 2` satisfies is broken — the ASAP depth is `15` against `12·1 − 5 = 7`,
the walk emits `16` operations against `14·1 − 6 = 8`, the qubit footprint escapes its own band at
wire `4`, and the record slot `cb` is written TWICE against `n = 1` slot.  ⇒ `measAdder_W`'s
`2 ≤ n` is load-bearing on FIVE independent columns, as compiled theorems rather than as prose.

★ **THE FIFTH LIMB IS NEW BECAUSE THE PROGRAM'S RECORD COLUMN IS NEW** (2026-08-17): until the
lowering honoured `Circ.measure`'s second index the releases aliased their outcome onto the carry
wire, so there were no record slots to collide.  Nothing was weakened to add it; `N` got STRICTLY
harder to refute.

⚠ **THIS REPLACED A DISJUNCTION BOTH OF WHOSE LIMBS WERE TRUE OF THE CORRECTED PROGRAM** — see
§5a.  The old limbs are not deleted: they are `measAdder_coherence_at_n2` and
`measAdder_S_at_width_one`, and `measAdder_N_retired` still carries their disjunction. -/
def measAdder_N_false_at : Prop :=
  (Circ.costN? 0 envOne [] (elabProg envOne)
      = some { t := 7 * nOf envOne, toff := nOf envOne, cliff := 14 * nOf envOne - 6, rot := 0,
               meas := nOf envOne })
  ∨ (circDepth envOne [] (elabProg envOne) = 12 * nOf envOne - 5)
  ∨ ((opWires envOne [] (elabProg envOne)).length = 14 * nOf envOne - 6)
  ∨ measAdder_N_false_at_width_one_space
  ∨ measAdder_N_false_at_width_one_slots

/-! ### §5c. `N_refuted`, DISCHARGED — four closed `Circ` computations at `envOne`

⚠ These four USED to live downstream (`MeasAdderResource` §R5/§R9, `MeasAdderDepth` §D5,
`MeasAdderSpace` §N2), where they could not reach `measAdderSpec`'s `N_refuted` slot.  They are
here now, so the record DISCHARGES the field instead of taking it as a hypothesis.  Each is a
closed evaluation of the shipped `elabProg` at `envOne`, by `rfl`; nothing is `decide`d. -/

/-- The concrete cost at `n = 1`.  `meas := 2` against `toff := 1` is the whole degeneracy. -/
theorem measAdder_cost_at_width_one :
    Circ.costN? 0 envOne [] (elabProg envOne)
      = some ({ t := 7, toff := 1, cliff := 17, rot := 0, meas := 2 } : Cost) := rfl

/-- ⚠ LIMB 1 REFUTED — the `R_count` vector is FALSE at `n = 1`: `meas` and `toff` disagree. -/
theorem measAdder_R_count_is_false_at_width_one :
    Circ.costN? 0 envOne [] (elabProg envOne)
      ≠ some { t := 7 * nOf envOne, toff := nOf envOne, cliff := 14 * nOf envOne - 6, rot := 0,
               meas := nOf envOne } := by
  intro h
  rw [measAdder_cost_at_width_one, show nOf envOne = 1 from rfl] at h
  simp [Cost.mk.injEq] at h

/-- The concrete ASAP depth at `n = 1`. -/
theorem measAdder_depth_at_width_one : circDepth envOne [] (elabProg envOne) = 15 := rfl

/-- ⚠ LIMB 2 REFUTED — `15 ≠ 12·1 − 5 = 7`. -/
theorem measAdder_depth_false_at_width_one :
    circDepth envOne [] (elabProg envOne) ≠ 12 * nOf envOne - 5 := by
  rw [measAdder_depth_at_width_one, show nOf envOne = 1 from rfl]
  omega

/-- The concrete operation count at `n = 1`. -/
theorem measAdder_ops_at_width_one : (opWires envOne [] (elabProg envOne)).length = 16 := rfl

/-- ⚠ LIMB 3 REFUTED — `16 ≠ 14·1 − 6 = 8`. -/
theorem measAdder_ops_false_at_width_one :
    (opWires envOne [] (elabProg envOne)).length ≠ 14 * nOf envOne - 6 := by
  rw [measAdder_ops_at_width_one, show nOf envOne = 1 from rfl]
  omega

/-- The escaping qubit, exhibited: `gidneyMeasFirstRev` reads `read 1 = 4`, which at `n = 1` does
not exist.  The whole `Circ.qubitWires` list at `envOne`, by `rfl` inside the `show`.

⚠ RE-TRANSCRIBED 2026-08-17, AND ONTO A DIFFERENT ANALYSIS.  It used to be the `Circ.wires` list
`[0,1,2, 0,1, 2,2,2,2,1,0,1,1,2, 2,4,2,3,2,2,2,2,1,0,1,1,2]` (27 entries).  Two things moved:
* `Circ.wires` still has 27 entries but its 4 record positions changed from `2` to `0` — each
  release now writes a RECORD SLOT instead of aliasing the carry wire `2` (positions 7, 8 and
  20, 21 of the list).  ⚠ Since 2026-08-19 that slot is `3` (= `cbOf envOne`), not `0`; the QUBIT
  list below is unaffected, because `Circ.qubitWires` drops record positions entirely;
* the statement moved to `Circ.qubitWires`, which drops those 4 record positions entirely and
  leaves 23.  That is the list below, and it is the list `measAdder_R_space`'s qubit clause is
  about, so the `N` limb and the `R` line now speak of the same object. -/
theorem measAdder_wires_at_width_one_escape :
    4 ∈ Circ.qubitWires envOne [] (elabProg envOne) := by
  show 4 ∈ ([0, 1, 2, 0, 1, 2, 2, 1, 0, 1, 1, 2, 2, 4, 2, 3, 2, 2, 1, 0, 1, 1, 2] : List Nat)
  simp

/-- ⚠ LIMB 4 REFUTED — the qubit footprint escapes `[0, 3·1)`. -/
theorem measAdder_space_false_at_width_one : ¬ measAdder_N_false_at_width_one_space := by
  intro h
  have := h 4 measAdder_wires_at_width_one_escape
  rw [show nOf envOne = 1 from rfl] at this
  omega

/-- ★ **THE RECORD COLUMN AT `n = 1`, MEASURED: SLOT `3` IS WRITTEN TWICE.**  `gidneyMeasReverse`
hands `gidneyMeasLastRev (n−1)` the slot `cb` and `gidneyMeasFirstRev` the slot `cb + n − 1`; at
`n = 1` those are one and the same slot, and `cb = cbOf envOne = 3·1 = 3`.  `Circ.measSlots` is
deliberately NOT deduplicated (`Elaborate.lean:55`) precisely so that this is visible.  By `rfl` on
the shipped elaboration.

⚠ THE ADDRESS MOVED, 2026-08-19 — `[0, 0]` to `[3, 3]` — because the record base is now the
program's own qubit width `3n` instead of a free `cb` an environment could set to `0`.  The
DEGENERACY is unchanged (two writes, one slot); only its address is.  ⚠ And note the allocation
itself was reversed at the same time (`gidneyMeasLastRev` used to take `cb + n − 1` and
`gidneyMeasFirstRev` `cb`); at `n = 1` the reversal is invisible because both ends are the same
cell, which is exactly why this limb survives it unchanged. -/
theorem measAdder_slots_at_width_one :
    Circ.measSlots (elabProg envOne) envOne [] = [3, 3] := rfl

/-- ⚠ LIMB 5 REFUTED — `2` writes for `1` slot: the record write-once discipline fails at `n = 1`.
★ This is the SAME underlying degeneracy as `meas = 2 > toff = 1`, seen in the record column
instead of the cost column; before the record index was honoured it had no expression there at
all. -/
theorem measAdder_slots_false_at_width_one : ¬ measAdder_N_false_at_width_one_slots := by
  intro h
  rw [measAdder_N_false_at_width_one_slots, measAdder_slots_at_width_one,
    show nOf envOne = 1 from rfl] at h
  simp at h

/-- **★★★★★★ `measAdderSpec`'s `N_refuted` SLOT, DISCHARGED.**  All five named configurations are
FALSE, and each is attributable to the `n = 1` degeneracy alone.  ⇒ the record no longer takes an
`hNrefuted` hypothesis: `N` is a CLOSED line of `SPECS.md` §3. -/
theorem measAdder_N_refuted_holds : ¬ measAdder_N_false_at := by
  rintro (h | h | h | h | h)
  · exact measAdder_R_count_is_false_at_width_one h
  · exact measAdder_depth_false_at_width_one h
  · exact measAdder_ops_false_at_width_one h
  · exact measAdder_space_false_at_width_one h
  · exact measAdder_slots_false_at_width_one h

/-- **★★★★★ `W`'s `2 ≤ n` IS LOAD-BEARING, AND HERE IS THE TERM THAT PROVES IT.**  The elaboration
at `n = 1`, in full, by `rfl` against the real program — no evaluator, no `#guard`, no trust.

★ **RE-TRANSCRIBED 2026-08-15 FROM THE ELABORATION ITSELF**, at `elabFuel = 24`, exactly as the
⚠⚠⚠ note below instructs — printed, not remembered, and the `CX 2 2` claim DELETED rather than
preserved.  Read the right-hand side; TWO facts, not three:

* `measure 2 3` — TWICE, each behind its own `H 2` and its own `cif 3`.  The single carry is
  released by `gidneyMeasLastRev 0` AND again by `gidneyMeasFirstRev`: at `n = 1` the two ends of
  the ripple are the same cell, so the release runs twice on one wire.  ★ This is the fact `R` sees
  too — the cost at `n = 1` is `meas := 2` against `toff := 1` (`#guard` §7), one release per
  Toffoli being the invariant every `n ≥ 2` satisfies.
  ★★ **AND SINCE 2026-08-17 IT IS ALSO VISIBLE IN THE RECORD COLUMN.**  The second index of
  `measure` used to be discarded by the lowering, so the cells aliased the outcome onto the carry
  wire and both releases read `measure 2 2`.  They now write a REAL slot — `cb` for
  `gidneyMeasLastRev (n−1)` and `cb + n − 1` for `gidneyMeasFirstRev` — and at `n = 1` those are
  the SAME slot.  ⚠ **AND SINCE 2026-08-19 THAT SLOT IS `3`, NOT `0`**: the record base is the
  program's own qubit width `3·n` (`cbOf`), so the term below shows `measure 2 3` twice.  Slot `3`
  is written twice, and a record write is an XOR onto a cell that starts at `0`, so the second
  `cif 3` reads the XOR of the two outcomes rather than its own.  That is
  `measAdder_slots_at_width_one` (§5c) and the fifth limb of `measAdder_N_false_at`.
* wires `3` and `4` — outside `[0, 3·1)`, the band `n = 1` licenses.  `CX 2 4` and `CX 2 3` are
  `gidneyMeasFirstRev` reading `read 1` and `target 1`, which at `n = 1` do not exist.

⚠⚠⚠ **CORRECTED 2026-08-16 — THIS PARAGRAPH USED TO SAY "at `n = 1` THE OBJECT IS NOT AN ADDER",
AND THAT IS FALSE.**  ON BASIS STATES the `n = 1` object *is* a correct one-bit adder: the ANDN
invariant `c = r ∧ ¬t` holds at the FIRST release, the two out-of-band writes `CX 2 4` / `CX 2 3`
fire with control wire `2` already at `|0⟩` and are therefore the IDENTITY at every `dim`
(`MeasAdderSpace.measAdder_cx24_at_dim3_is_proj0`, `cx_out_of_band_channel_is_identity` — at
`dim ≤ 4` the emitted operator is `pad_u dim 2 proj0`, NOT the zero matrix), and the SECOND release
runs on a diagonal input and leaves the state pure.  This is `measAdder_S_at_width_one`, and it is
believed TRUE (§5a).  ⇒ **WHAT ACTUALLY FAILS AT `n = 1` IS (i) THE WHOLE `R` COLUMN and (ii)
COHERENCE.**  (i) is PROVED — `measAdder_N_refuted_holds` refutes all four `R`-column limbs at
`envOne` (§5c).  (ii) is the second release, whose ANDN invariant is broken because wire `2` is
released twice: the fixup signs of the `(1,1)` and `(0,0)` branches are `−1` and `+1` and the
off-diagonal is annihilated.  That is stated, and left OPEN, at
`measAdder_N_false_at_coherence_width_one`.

⚠ And note what a basis-state rail says about it: `Circ.denote` sends `H` to the identity and
`X t ⨾ CZ ⨾ X t` to the identity, so on that rail the `n = 1` circuit "computes `a + b`" — which,
after the correction above, is the RIGHT answer for the wrong reason.  The degeneracy that rail
misses is the COHERENCE one, and it is visible only on the canonical path.

⚠⚠ **WHAT THIS THEOREM IS NOT.**  It is a SYNTACTIC fact — an equality of elaborated `Circ` terms.
It does not mention `c_eval`, `toBaseCom`, or any state, so **it does not by itself refute
`measAdder_S` at `n = 1`** — and, since `measAdder_S_at_width_one` is now believed TRUE, there is
nothing there to refute.  What this term supplies is the two facts the LIVE `N` line reads off it:
the release runs twice on wire `2` (which is both the `meas = 2 > toff = 1` cost degeneracy and
the broken ANDN invariant), and there are writes to wires `3` and `4` (which is the space limb).

★ **AND THE TERM IS ALSO THE POSITIVE CONTROL ON THE PROGRAM CORRECTION.**  `Circ.skip` appears
where `gidneyLast 0`'s and `gidneyMeasLastRev 0`'s incoming-carry `CX` used to be: the
`ite (nonzero i)` guards fire at `i = 0` and leave a hole, which is the honest circuit (there is no
incoming carry into bit `0`).  A reader can see from this one `rfl` both that the self-loop is gone
and where it was.

⚠⚠⚠ **REFUTED AS WRITTEN, 2026-08-14 — THE PROGRAM WAS CORRECTED UNDER THIS THEOREM.**  Do not
"repair" it by re-transcribing the term until you have read this.  The owner authorised correcting
the PROGRAM (`GidneyPrograms.lean` §2.0 and the `gidneyLast`/`gidneyMeasLastRev` truncation guards),
and this `rfl` is stated against the term the program used to elaborate to.  Two of its three
constituent facts SURVIVE and one is DEAD:

* ☠ **`CX 2 2` — DEAD.**  Both carriers of `3·(i-1)+2` now wrap that `CX` in `ite (nonzero i)`, and
  at `i = 0` there is genuinely no incoming carry, so the guarded arm is the honest circuit.
  `FormalRV/QParamSpec/Core/WireCensus.lean` §7 measures `aliases (instAdder 1) = []` (with two attributable
  negative controls, and a `callCount = 0` pin against a fuel-starved vacuous pass).
  ⇒ THE FIRST OF THE THREE REASONS `2 ≤ n` WAS LOAD-BEARING NO LONGER HOLDS.
* ✔ **The single carry is released TWICE — SURVIVES.**  At `n = 1` the ripple has one rung, so
  `gidneyMeasLastRev 0` and `gidneyMeasFirstRev` are the same cell and both release wire `2`.  That
  degeneracy PRE-DATES the correction and was not touched by it.
* ✔ **Writes to wires `3` and `4`, outside `[0, 3·1)` — SURVIVE**, unchanged.

⇒ `2 ≤ n` IS STILL LOAD-BEARING, on two facts instead of three.  `W` does not weaken.

⚠ THE TERM ALSO CHANGED FOR A SECOND, INDEPENDENT REASON: each release is no longer
`measure 2 2 ⨾ cif 2 (X 2)` (`Circ.mz`, a COMPUTATIONAL-BASIS measure-and-reset) but Gidney's
X-basis measured AND-uncompute, `H 2 ⨾ measure 2 0 ⨾ cif 0 ((X 1 ⨾ CZ 0 1 ⨾ X 1) ⨾ X 2)`
(⚠ `measure 2 0`/`cif 0`, not `measure 2 2`/`cif 2`, since 2026-08-17 — see the bullet above).  That is
the defect `GE2021/AdderWeldObstruction.lean` PROVED (`no_weld_exists`) and this file's header cites
as the mechanism for `N_refuted`.  ★ Note the consequence for §5's own caveat: the corrected release
is STILL invisible to the basis-state rail (`runAt` sends `H` to the identity and `X t ⨾ CZ ⨾ X t`
to the identity), so "visible only on the canonical path" is if anything more true than before.

★★ **REPAIRED 2026-08-15, BY THE FOUR STEPS THIS NOTE PRESCRIBED.**  The `Circ.call` placement lane
landed; `lake build FormalRV.QParamSpec.MeasAdder` reaches this file; the term below was PRINTED from
`elabAt gidneyGadgets [] 24 [("n",1)] measAdder` (⚠ RE-PRINTED 2026-08-19 after `cb` left `params`
— the two `measure`/`cif` record indices moved from `0` to `3` and NOTHING else in the term moved)
and transcribed, and the `CX 2 2` claim is deleted rather than preserved.  ⚠ A fifth step the note did not anticipate was needed: at
`elabFuel = 16` the print is a HALF-ELABORATED term (see `elabFuel`), so transcribing it at the
fuel this file then shipped would have produced a `rfl` that passes and means nothing.

★ Both surviving facts are visible in the term, and so is the correction: `Circ.skip` sits where
each guarded incoming-carry `CX` was. -/
theorem measAdder_n_one_is_degenerate :
    elabProg [("n", 1)]
      = ((Circ.skip ⨾ (Circ.CCX (.lit 0) (.lit 1) (.lit 2) ⨾ Circ.skip))
         ⨾ ((Circ.skip ⨾ Circ.CX (.lit 0) (.lit 1))
            ⨾ ((Circ.skip
                  ⨾ (Circ.H (.lit 2)
                     ⨾ (Circ.measure (.lit 2) (.lit 3)
                        ⨾ Circ.cif (.lit 3)
                            ((Circ.X (.lit 1)
                                ⨾ (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))
                                   ⨾ Circ.X (.lit 1)))
                             ⨾ Circ.X (.lit 2)))))
               ⨾ (Circ.skip
                  ⨾ (Circ.CX (.lit 2) (.lit 4)
                     ⨾ (Circ.CX (.lit 2) (.lit 3)
                        ⨾ (Circ.H (.lit 2)
                           ⨾ (Circ.measure (.lit 2) (.lit 3)
                              ⨾ Circ.cif (.lit 3)
                                  ((Circ.X (.lit 1)
                                      ⨾ (Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))
                                         ⨾ Circ.X (.lit 1)))
                                   ⨾ Circ.X (.lit 2)))))))))) := by
  rfl

/-! ## §6. ★ THE RECORD — every line a field, every open obligation a named hypothesis

`SPEC_NORM.md` rule 8: weakening is a spec change, never a proof detail.  The mechanism here is
that the obligations are HYPOTHESES: `measAdderSpec` cannot be applied until each is proved, none
can be quietly dropped, and a lane that weakens one has to change a type in this file. -/

/-- **★★★★★★ `SPECS.md` §3, AS A `GadgetSpec`.**

The NINE hypotheses are the nine still-open obligations, in `SPEC_NORM.md`'s priority order.

★★ **THE TENTH IS GONE BECAUSE IT IS DISCHARGED, NOT BECAUSE IT WAS DROPPED.**  `N_refuted` used
to be an `hNrefuted` hypothesis and is now supplied by `measAdder_N_refuted_holds` (§5c) — the
field is filled by a theorem in this file, so the `N` line of `SPECS.md` §3 is CLOSED.  ⚠ That was
only possible after the `N_false_at` CONTENT was repaired: the disjunction the field used to carry
was true of the corrected program and its refutation was therefore unprovable (§5a).  Weakening is
a spec change and this one is a spec change — recorded here, in §5a, and in the file header.

Two of the remaining nine are the record's own anti-vacuity guards and are named for what they
rule out:

* `hLowers` — the lowering SUCCEEDS and does at least one operation (`0 < comOps`), which `cskip`
  and any `useq` chain of `cskip`s cannot supply.  ★ It is also what closes the ONE vacuity channel
  the fuel constant opens: `measAdder_S` and `measAdder_A` are both `∀ C, lowerProg … = some C → …`,
  so if `elabFuel = 16` were ever insufficient at some large `n`, `lowerProg` would be `none` and
  both would be vacuously true at that point.  `hLowers` forbids it at every `W`-admitted point.
* `hLoopsLive` — no loop is empty in the elaborated program.  ⚠ **HONESTLY, THIS ONE IS VACUOUS
  HERE**, and saying so is part of the spec: `elabAt` unrolls every loop, so the elaborated term
  has no `forRange` at all and `loopsRun` returns `true` structurally.  The non-vacuous reading is
  on the `R`-path object, which KEEPS loops symbolic — and there `loopsRun` is `false` at `n = 2`
  and `true` at `n ≥ 3` (`#guard` §7).  That is NOT a defect: at `n = 2` the adder genuinely has no
  interior cell, so its interior loop is genuinely empty.  It is exactly the situation
  `rots-some-is-vacuous-at-zero-trips` warns about, and it is benign here BECAUSE `S`, `A` and `R`
  are all checked at `n = 2` independently.  ⚠ The FIELD is still a dead guard, and repairing that
  is a change to `FormalRV/QParamSpec/Norm.lean`, not to this file.

⚠ **THE `R_depth` SLOT CARRIES THREE NAMED PROPS**, because `GadgetSpec` has `R_count` and
`R_depth` and no `R_space`: `measAdder_R_depth ∧ measAdder_R_space ∧ measAdder_R_same_object`.
Each is a separate `def` with its own name, so none can be dropped or silently weakened; the record
should grow an `R_space` field and a bridging field, and until it does this is where they live. -/
noncomputable def measAdderSpec
    (hLowers : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C)
    (hLoopsLive : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      loopsRun [] env (elabProg env) = true)
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (hR : ∃ ce : CostExpr,
      Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce)
    (hRdepth : measAdder_R_depth)
    (hRspace : measAdder_R_space)
    (hRsame : measAdder_R_same_object)
    (hNmoves : measAdder_N_moves) :
    GadgetSpec where
  name := "measAdder"
  prog := measAdder
  genv := genv
  aenv := []
  fuel := fun _ => elabFuel
  W := measAdder_W
  S := measAdder_S
  lowers := hLowers
  loopsLive := hLoopsLive
  S_holds := hS
  A := measAdder_A
  A_holds := hA
  rknown := []
  rfuel := rFuel
  R_count := measAdder_R_count
  R_holds := hR
  R_depth := measAdder_R_depth ∧ measAdder_R_space ∧ measAdder_R_same_object
  R_depth_holds := ⟨hRdepth, hRspace, hRsame⟩
  N_moves := measAdder_N_moves
  N_moves_holds := hNmoves
  N_false_at := measAdder_N_false_at
  N_refuted := measAdder_N_refuted_holds

section Consequences
variable
  (h1 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C)
  (h2 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    loopsRun [] env (elabProg env) = true)
  (h3 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
    ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
  (h4 : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
  (h5 : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder) = some ce ∧ measAdder_R_count ce)
  (h6 : measAdder_R_depth) (h6b : measAdder_R_space) (h6c : measAdder_R_same_object)
  (h7 : measAdder_N_moves)

/-- **THE SPEC IS ABOUT `FormalRV.QParamSpec.Programs.measAdder`** — the circuit is a field, and it is this
circuit.  `rfl`, so it breaks loudly if the program is repointed. -/
theorem measAdderSpec_prog :
    (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).prog = measAdder := rfl

/-- …resolved in the environment this file names, and elaborated at the fuel it names. -/
theorem measAdderSpec_genv_and_fuel :
    (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).genv = gidneyGadgets
      ∧ (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).aenv = []
      ∧ (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).fuel [] = 24 :=
  ⟨rfl, rfl, rfl⟩

include h1 h2 h3 h4 h5 h6 h6b h6c h7 in
/-- **★★★★★ WHAT THE RECORD THEN DELIVERS.**  `GadgetSpec.S_on_the_circuit`, instantiated: at every
`W`-admitted parameter point the program's own lowering exists, performs at least one operation, and
satisfies `S`.  No extra hypothesis — this is the record's whole purpose, and it is why `S` had to
be a field of an object carrying the circuit rather than a free-standing theorem. -/
theorem measAdder_S_on_the_circuit (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    ∃ C : BaseCom dim, lowerProg dim env = some C ∧ 0 < comOps C ∧ measAdder_S dim env C :=
  (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).S_on_the_circuit dim env hw

include h1 h2 h3 h4 h5 h6 h6b h6c h7 in
/-- **★★★★★ AND THE `R` LINE IS ∀-PARAMETRIC BY CONSTRUCTION.**  One symbolic cost expression
satisfies `measAdder_R_count`, and it computes the shipped concrete count at EVERY environment.
Nothing here elaborates: the resource path never meets `BaseCom`. -/
theorem measAdder_R_at_every_env :
    ∃ ce : CostExpr, measAdder_R_count ce ∧
      ∀ (env' : VarEnv) (aenv' : ArrEnv),
        Circ.costN? 0 env' aenv' (Circ.pevalAt genv [] [] rFuel measAdder)
          = some (ce.eval env' aenv') :=
  (measAdderSpec h1 h2 h3 h4 h5 h6 h6b h6c h7).R_holds_at_every_env

include h6 h6b h6c in
/-- **★★★★★ AND THE DEPTH, THE SPACE AND THE COUNT ARE ABOUT ONE CIRCUIT.**  The three `R` lines
that `GadgetSpec` crams into its single `R_depth` slot, unpacked: exact ASAP depth `12n−5` against
`14n−6` operations, QUBIT footprint EXACTLY `[0, 3n)` and RECORD footprint EXACTLY `[cb, cb+n)`,
and the elaborated object costed identically to the loops-symbolic object `measAdder_R_count` is
proved on.  Without the third the first two are claims about circuits nothing relates.

⚠ THIS DOCSTRING SAID `7n−4` / `10n−6` UNTIL 2026-08-17 — the figures the file itself re-derived and
refuted on 2026-08-15 (`measAdder_R_depth`, and the negative-control `#guard` in §7).  A stale
number in a docstring beside the Prop that refutes it is the same defect class the file records
elsewhere; corrected in place, not deleted. -/
theorem measAdder_R_lines_are_one_circuit :
    measAdder_R_depth ∧ measAdder_R_space ∧ measAdder_R_same_object := ⟨h6, h6b, h6c⟩

end Consequences

/-! ## §7. INSTANTIATION CHECKS — `#guard`, small scale, NEVER the claim

`SPEC_NORM.md` rule 3.  These run the shipped evaluators (`Circ.instantiate`, `Circ.cost`,
`circDepth`, `Circ.denote`) at concrete `n`; they are evidence that the ∀-statements above are not
false for a stupid reason, and they are not proofs of anything. -/

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

-- ⚠⚠ `cb` MOVED FROM `0` TO `3n` ON 2026-08-18, AND THE MOVE IS THE POINT.  `measAdder_W` demanded
-- `3n ≤ cb` (separation) and `cb + n ≤ dim` (containment), so `[("n",n),("cb",0)]` was NOT a
-- `W`-admitted point — it is the configuration at which the record band sits ON the data band and
-- `Encodes` becomes contradictory.  A `#guard` at a point the spec excludes is evidence about
-- nothing, so `E` was the SMALLEST separated base.  ★ Everything below was RE-MEASURED at it.
--
-- ⚠⚠⚠ 2026-08-19 — AND THE `("cb", 3 * n)` BINDING IS NOW **DEAD**, SO IT IS REMOVED.  `cb` left
-- `params`; the program passes its own qubit width `3·n`.  MEASURED: `elabProg [("n",n)]` and
-- `elabProg [("n",n),("cb",37)]` are the SAME TERM at n = 1,2,3,4, so a binding for `"cb"` here
-- would change nothing at all — and a `#guard` that SWEEPS such a binding is one measurement
-- repeated once per sweep value, passing for a reason unrelated to its own name.  Every sweep
-- below has therefore been moved off `measAdder` and onto `gadgetAt`, where `cb` is still a real
-- caller-supplied parameter, or restated at the single base the program can now be in.
private def E (n : Nat) : VarEnv := [("n", n)]
private def sizes : List Nat := [2, 3, 4, 5, 6, 7, 8]

-- ★ THE GADGET, AT A LITERAL BASE — the one place `cb` is still free, and therefore the only place
-- a `cb` sweep measures anything.  `measAdder = call "gidneyAddMeasured" [n, 3·n]` (MEASURED), so
-- `gadgetAt n (3 * n)` is the program's own callee at the program's own base.
private def gadgetAt (n cb : Nat) : Circ :=
  elabAt genv [] elabFuel []
    (Circ.call "gidneyAddMeasured" [GExpr.lit n, GExpr.lit cb] MapExpr.idM)
private def cbs : List Nat := [0, 1, 5, 37]


-- ── the environment: no shadowing, so `genv` and `FormalRV.QParamSpec.GadgetLibrary.fullEnv` elaborate the same term ──
#guard rep "measAdder: exerciseGadgets prefix does not shadow the Gidney library"
  (elabAt (FormalRV.QParamSpec.Oracles.exerciseGadgets ++ gidneyGadgets) [] elabFuel (E 4) measAdder
    == elabAt gidneyGadgets [] elabFuel (E 4) measAdder)

-- ── the fuel: 24 is stable across widths; 18 is not; and `hasCall` is NOT a guard ──
#guard rep "measAdder: elabFuel is stable and n-independent"
  (sizes.all (fun n => elabProg (E n) == elabAt genv [] 256 (E n) measAdder))
-- ⚠⚠ THE PREVIOUS `elabFuel = 16` FAILED THIS GUARD AT EVERY n ≥ 3, 2026-08-15.  The floor is 15 at
-- n ≤ 2 and 19 at n ≥ 3 (measured; table in `elabFuel`'s docstring), because at n ≤ 2 the interior
-- loop has zero trips and the deepest path through `gidneyMeasInteriorRev` does not exist.  16 sat
-- in the gap between the two plateaus, so the old one-sided check — 13 insufficient at n = 3 — could
-- not see it: a lower bound at one width says nothing about a floor that is not width-uniform.
-- Now pinned from BOTH sides, and the upper side is what the spec actually depends on.
#guard rep "measAdder: fuel 18 is NOT enough at n = 3 (the floor is real, and it is 19)"
  (elabAt genv [] 18 (E 3) measAdder != elabAt genv [] 256 (E 3) measAdder)
-- ⚠ ATTRIBUTABLE: the floor really does STEP at n = 3, which is the fact 16 fell through.  14 fails
-- at n = 2 and 15 succeeds there, while 18 fails at n = 3 — two different plateaus, both exhibited.
#guard rep "measAdder: the floor STEPS at n = 3 (15 suffices at n = 2, 18 does not at n = 3)"
  (elabAt genv [] 15 (E 2) measAdder == elabAt genv [] 256 (E 2) measAdder
    && elabAt genv [] 14 (E 2) measAdder != elabAt genv [] 256 (E 2) measAdder)
-- ⚠⚠ AT FUEL 8 THE TERM IS CALL-FREE AND STILL NOT ELABORATED.
#guard rep "measAdder: hasCall = false does NOT mean elaborated"
  (!(elabAt genv [] 8 (E 1) measAdder).hasCall
    && elabAt genv [] 8 (E 1) measAdder != elabProg (E 1))

-- ── `W`: the band bound is exact for n ≥ 2 and FALSE at n = 1 ──
-- ⚠ `Circ.qubitWires`, NOT `Circ.wires`: since 2026-08-17 the releases write RECORD SLOTS
-- `cb + i` and `Circ.wires` merges those into the qubit index space (its own docstring,
-- `GateLang.lean:1311`).  `W`'s band bound is a QUBIT claim, so it is measured on the qubit
-- analysis; the record side is measured separately below.
#guard rep "measAdder W: qubit footprint ⊆ [0, 3n) for n ≥ 2"
  (sizes.all (fun n => (Circ.qubitWires (E n) [] (elabProg (E n))).all (fun w => w < 3 * n)))
#guard rep "measAdder W: n = 1 writes OUTSIDE its own band (2 ≤ n is load-bearing)"
  (!((Circ.qubitWires (E 1) [] (elabProg (E 1))).all (fun w => w < 3 * 1)))

-- ── `R`: the count and the depth, at seven sizes ──
-- ⚠ `Circ.costN?`, NOT `Circ.cost`: the latter is `(cost? …).getD {}` (`GateLang.lean:1471`), so a
-- REFUSED tally reads as the all-zero vector.  `some` is the honest form and the draft used the
-- `.getD` one here.
#guard rep "measAdder R_count: n Toffoli, 14n-6 Clifford, n measurements"
  (sizes.all (fun n => Circ.costN? 0 (E n) [] (elabProg (E n))
    == some ({ t := 7 * n, toff := n, cliff := 14 * n - 6, meas := n } : Cost)))
-- ⚠⚠ THIS GUARD IS CAPPED AT n ≤ 4, AND THE CAP IS NOT SILENT.  `ExH.circDepth` carries its
-- scheduler state as a `ready : Nat → Nat` CLOSURE that is rebuilt per operation, so a lookup costs
-- O(#ops already scheduled) and the walk is quadratic with a large constant: n ≤ 4 runs in seconds,
-- n = 5 did not finish in ten minutes.  The figures ARE measured at n = 5 (depth 55, ops 64) and
-- n = 6 (67, 78) — by replaying ExH's own ASAP rule with an accumulator instead of a closure — and
-- both match `12n−5` / `14n−6`.  They are not pinned here because the guard would dominate the
-- build.  ⇒ the formula is fitted at n ∈ {2,3,4,5,6} and pinned at n ∈ {2,3,4}.
#guard rep "measAdder R_depth: ASAP depth = 12n-5, operations = 14n-6 (n <= 4; see note)"
  ([2, 3, 4].all (fun n => circDepth (E n) [] (elabProg (E n)) == 12 * n - 5
    && (opWires (E n) [] (elabProg (E n))).length == 14 * n - 6))
-- ⚠ AND THE OLD FIGURES ARE REFUTED, NOT JUST REPLACED — a negative control, so that a future
-- regression to `7n−4` cannot pass silently.
#guard rep "measAdder R_depth: the OLD 7n-4 / 10n-6 figures are FALSE on this program"
  ([2, 3, 4].all (fun n => circDepth (E n) [] (elabProg (E n)) != 7 * n - 4
    && (opWires (E n) [] (elabProg (E n))).length != 10 * n - 6))
-- ★ NO LAYER HOLDS THREE GATES, and exactly `2n−1` hold two.  This is what refutes the old
-- docstring's attribution of the depth saving to a `finalCxCascade` collapsing into ONE layer —
-- such a layer would have width n.  `(14n−6) − (12n−5) = 2n−1` is the whole of the gap.
#guard rep "measAdder R_depth: ops - depth = 2n-1 (max layer width 2, never n)"
  ([2, 3, 4].all (fun n =>
    (opWires (E n) [] (elabProg (E n))).length - circDepth (E n) [] (elabProg (E n)) == 2 * n - 1))
#guard rep "measAdder R_depth: the isSome guard is not free (the un-elaborated program fails it)"
  ((opSupports (E 3) [] 0 [] [] (elabProg (E 3))).isSome
    && !(opSupports (E 3) [] 0 [] [] measAdder).isSome)
#guard rep "measAdder R: the symbolic cost exists on the pevalAt object and NOT on the program"
  ((Circ.costSym (Circ.pevalAt genv [] [] rFuel measAdder)).isSome
    && !(Circ.costSym measAdder).isSome)
#guard rep "measAdder R_count: the symbolic cost evaluates to the claimed vector"
  (sizes.all (fun n => Circ.costN? 0 (E n) [] (Circ.pevalAt genv [] [] rFuel measAdder)
    == some ({ t := 7 * n, toff := n, cliff := 14 * n - 6, meas := n } : Cost)))
-- ⚠⚠ REPOINTED 2026-08-19 — THIS GUARD USED TO SWEEP A DEAD BINDING.  It read
--   `Circ.costN? 0 [("n", n), ("cb", cb)] [] (pevalAt … measAdder)` over `cb ∈ {0,1,5,37}`,
-- and after `cb` left `params` that is the SAME environment four times: it would have compared a
-- value to itself and passed while measuring nothing.  `cb` is still a genuine parameter of
-- `gidneyAddMeasured`, so the cb-independence of the cost is measured THERE — on the elaborate and
-- on the loops-symbolic object, at four bases including one far outside the register.
#guard rep "measAdder R_count: the gadget's cost does not depend on its record base cb"
  (sizes.all (fun n => cbs.all (fun cb => Circ.costN? 0 [] [] (gadgetAt n cb)
      == some ({ t := 7 * n, toff := n, cliff := 14 * n - 6, meas := n } : Cost))))
#guard rep "measAdder R_count: cb-independence holds on the loops-SYMBOLIC object too"
  ([2, 3, 4].all (fun n => cbs.all (fun cb =>
    Circ.costN? 0 [] [] (Circ.pevalAt genv [] []
        rFuel (Circ.call "gidneyAddMeasured" [GExpr.lit n, GExpr.lit cb] MapExpr.idM))
      == some ({ t := 7 * n, toff := n, cliff := 14 * n - 6, meas := n } : Cost))))

-- ── `R` space: the QUBIT footprint is EXACTLY [0, 3n) — both directions, at every cb ──
-- ⚠ The upper bound alone is satisfied by a gadget touching one wire; the lower bound is what
-- makes "3n qubits" a claim and what a carry-recycling variant would falsify.
-- ⚠ ON THE PROGRAM there is exactly ONE base now, so the claim is measured at it, two-sided.
#guard rep "measAdder R_space: the qubit footprint is EXACTLY [0, 3n) on the shipped program"
  (sizes.all (fun n => (Circ.qubitWires (E n) [] (elabProg (E n))).all (fun w => w < 3 * n)
    && (List.range (3 * n)).all
         (fun w => List.contains (Circ.qubitWires (E n) [] (elabProg (E n))) w)))
-- ★ …and the cb-INDEPENDENCE of the qubit footprint — the fact the old four-way sweep was after —
-- is measured where cb is real: on the gadget.  (Repointed 2026-08-19; the old form swept a dead
-- binding on `elabProg` and was four copies of one measurement.)
#guard rep "measAdder R_space: the gadget's qubit footprint is [0, 3n) at EVERY record base cb"
  (sizes.all (fun n => cbs.all (fun cb =>
    (Circ.qubitWires [] [] (gadgetAt n cb)).all (fun w => w < 3 * n)
      && (List.range (3 * n)).all
           (fun w => List.contains (Circ.qubitWires [] [] (gadgetAt n cb)) w))))
-- ⚠⚠ AND THE OLD `Circ.wires` FORM IS REFUTED, NOT JUST REPLACED.  `Circ.wires` merges record
-- slots into the qubit index space, so the "footprint ⊆ [0, 3n)" claim is FALSE — which is exactly
-- why `measAdder_R_space` was restated on 2026-08-17 (it was an UNSATISFIABLE obligation of
-- `measAdderSpec`, not merely an unproved one).  A negative control, so a regression to the merged
-- analysis cannot pass silently.
--
-- ⚠⚠⚠ RESTATED 2026-08-19, AND THE RESTATEMENT IS A STRENGTHENING — READ THIS BEFORE TRUSTING IT.
-- It read `Circ.wires [("n",2),("cb",37)] … < 6`, i.e. "at the FAR-AWAY base 37 the records escape".
-- There is no cb = 37 instance of the program any more, and at the base the program now passes the
-- guard would still have passed — for a DIFFERENT reason (the records sit at 6,7, adjacent to the
-- band rather than far from it).  A control that passes for a reason other than the one it names is
-- the defect this file records elsewhere, so it is split in two and both halves are measured:
--   (a) on the PROGRAM, at EVERY admitted width — the merged form fails at all seven sizes, not at
--       one hand-picked base, so the old statement is not merely refutable but always false;
--   (b) on the GADGET at cb = 37 — the ORIGINAL witness, kept verbatim where it is still stateable.
#guard rep "measAdder R_space: the OLD Circ.wires form is FALSE at EVERY width (records escape [0,3n))"
  (sizes.all (fun n => !((Circ.wires (E n) [] (elabProg (E n))).all (fun w => w < 3 * n))))
#guard rep "measAdder R_space: …and on the gadget at the original far base cb = 37, n = 2"
  (!((Circ.wires [] [] (gadgetAt 2 37)).all (fun w => w < 6)))

-- ── `R` space, RECORD side: the slots are EXACTLY [cb, cb+n), each written ONCE ──
-- ★ NEW 2026-08-17.  Before the lowering honoured `Circ.measure`'s record index there was no
-- record column to measure: every release aliased its outcome onto its own carry wire.
#guard rep "measAdder R_space: record slots are exactly [3n, 4n), n writes for n slots"
  (sizes.all (fun n =>
    (Circ.measSlots (elabProg (E n)) (E n) []).length == n
      && (Circ.measSlots (elabProg (E n)) (E n) []).all (fun s => 3 * n ≤ s && s < 4 * n)
      && (List.range n).all
           (fun k => (Circ.measSlots (elabProg (E n)) (E n) []).contains (3 * n + k))))
-- ★ …and the same claim on the GADGET, ∀ cb — this is the half of the old four-way sweep that was
-- a real measurement, kept and repointed rather than dropped (2026-08-19).
#guard rep "measAdder R_space: the gadget's record slots are exactly [cb, cb+n) at EVERY cb"
  (sizes.all (fun n => cbs.all (fun cb =>
    (Circ.measSlots (gadgetAt n cb) [] []).length == n
      && (Circ.measSlots (gadgetAt n cb) [] []).all (fun s => cb ≤ s && s < cb + n)
      && (List.range n).all (fun k => (Circ.measSlots (gadgetAt n cb) [] []).contains (cb + k)))))
-- ★★★ NEW 2026-08-19 — THE SLOTS COME OUT IN **TIME** ORDER, ASCENDING, AND THAT IS PINNED.
-- `gidneyMeasReverse` used to allocate by CELL INDEX, which made `Circ.measSlots` (a program-order
-- list) come out DESCENDING: `[11, 10, 9]` at n = 3.  It now hands the k-th release IN TIME the
-- slot `cb + k`, so the list is ascending.  A SET-valued guard cannot see this, which is why the
-- one above is not enough: this one compares the list to `[3n, 3n+1, …, 4n−1]` positionally.
#guard rep "measAdder R_space: measSlots is ASCENDING [3n, 4n) in PROGRAM order (time-order alloc)"
  (sizes.all (fun n => Circ.measSlots (elabProg (E n)) (E n) []
    == (List.range n).map (fun k => 3 * n + k)))
-- ⚠ …and the write-once discipline FAILS at n = 1: the slot is written twice.  That is the fifth
-- limb of `measAdder_N_false_at`, and it is PROVED by `measAdder_slots_at_width_one`, not sampled.
-- ⚠ The address is `3` (= 3·1), not `0`, since the base is the program's own qubit width.
#guard rep "measAdder N_false_at (n=1, LIVE): the record slot is written TWICE"
  (Circ.measSlots (elabProg envOne) envOne [] == [3, 3])

-- ── `R` same object: the depth-side (elaborated) and count-side (loops-symbolic) circuits agree ──
#guard rep "measAdder R_same_object: costN? agrees on elabProg and on the pevalAt object"
  (sizes.all (fun n => Circ.costN? 0 (E n) [] (elabProg (E n))
    == Circ.costN? 0 (E n) [] (Circ.pevalAt genv [] [] rFuel measAdder)))

-- ── `loopsLive`: vacuous after elaboration, and genuinely false at n = 2 on the R-object ──
#guard rep "measAdder: loopsRun is vacuously true after elaboration (no loops survive)"
  (sizes.all (fun n => loopsRun [] (E n) (elabProg (E n))))
#guard rep "measAdder: on the R-object the interior loop is EMPTY at n = 2, live at n ≥ 3"
  (!loopsRun [] (E 2) (Circ.pevalAt genv [] [] rFuel measAdder)
    && [3, 4, 5].all (fun n => loopsRun [] (E n) (Circ.pevalAt genv [] [] rFuel measAdder)))

-- ── `S` / `A1`: the value action and the released carries, exhaustively at n = 2, 3 ──
-- ⚠ `Circ.denote` is the (classical record × register) rail, an UNTRUSTED evaluator here: it is
-- the only shipped Boolean semantics that handles `measure`/`cif`.  It is used to check that the
-- ∀-statements are not false at small n; it proves nothing, and §5 records where it LIES (n = 1).
private def runOut (n a b : Nat) : Nat → Bool :=
  (Circ.denote (E n) [] (elabProg (E n)) (adder_input_F n a b, fun _ => false)).1
#guard rep "measAdder S+A1: output = |a⟩|(a+b) mod 2ⁿ⟩|0…0⟩, all a b, n = 2 and 3"
  ([2, 3].all (fun n => (List.range (2 ^ n)).all (fun a => (List.range (2 ^ n)).all (fun b =>
    (List.range (3 * n)).all (fun k => runOut n a b k == adder_input_F n a ((a + b) % 2 ^ n) k)))))

-- ── `N`: the two branches of the falsifying configuration DISAGREE on a measured wire ──
private def runRec (n a b : Nat) : Nat → Bool :=
  (Circ.denote (E n) [] (elabProg (E n)) (adder_input_F n a b, fun _ => false)).2
-- ⚠ ORIENTATION: `meas_annihilates_disagreeing_offdiagonal` wants `true` on the KET.  The `(2,2)`
-- branch is the one reading `1`, so `(2,2)` is the ket of `measAdder_coherence_at_n2`
-- (§5a: the RETIRED coherence configuration — kept, re-polarised, no longer a falsifier).
-- ⚠⚠ THE SLOT MOVED, 2026-08-17, AND THIS GUARD FAILED UNTIL IT WAS FOLLOWED.  It read
-- `runRec 2 2 2 (carry_idx 1)`, i.e. record slot `carry_idx 1 = 5` — correct only because the
-- lowering used to DISCARD `Circ.measure`'s record index, so `measANDNRelease r t c` measured the
-- carry INTO ITSELF and the outcome of carry `i` landed at slot `3i+2`.  The cell became
-- `measANDNRelease r t c s` with a real slot `s`, and the address became `cb + i`; at `cb = 0`,
-- `i = 1` that was slot `1`, and at `cb = 3n = 6` it was slot `7`.
-- ⚠⚠⚠ **AND IT MOVED AGAIN ON 2026-08-19, FOR A DIFFERENT REASON — THE ALLOCATION REVERSED.**
-- `gidneyMeasReverse` now hands out slots in TIME order rather than by cell index, so
-- **slot `cb + k` carries the outcome of cell `n − 1 − k`**, not of cell `k`.  Carry `1` at
-- `n = 2` is released FIRST (it is `gidneyMeasLastRev 1`) and therefore lands in slot `cb + 0 = 6`.
-- MEASURED, `Circ.denote`'s record at `n = 2`, slots (6, 7):
--     (a,b) = (2,2) → (true, false)      (a,b) = (0,0) → (false, false)
-- so the branch ORIENTATION the note above depends on is unchanged — only the address is.  The
-- guard below therefore reads `3 * 2 + 0`, and the two guards after it pin the allocation itself so
-- that a future re-reversal cannot move this address silently again.
#guard rep "measAdder coherence_at_n2 (RETIRED, §5a): the KET branch (2,2) reads 1 and the BRA branch (0,0) reads 0"
  (runRec 2 2 2 (3 * 2 + 0) == true && runRec 2 0 0 (3 * 2 + 0) == false)
-- ★★★ WHICH SLOT CARRIES WHICH CELL, EXHIBITED AND ATTRIBUTABLE (NEW 2026-08-19).  At `n = 3`,
-- `a = b = 4 = 0b100` only the TOP cell (index 2) has a carry, and at `a = b = 1` only the BOTTOM
-- cell (index 0) starts one.  The two read-offs are complementary ends of the band, so neither can
-- pass by accident of the other.
--   MEASURED  (4,4) → slots (9,10,11) = (true, false, false)   ⇒ cell 2 lands in slot 3n + 0
--             (1,1) → slots (9,10,11) = (false, true,  true )  ⇒ cell 0 lands in slot 3n + 2
#guard rep "measAdder record: slot 3n+0 carries the TOP cell (n-1), n = 3, operands (4,4)"
  (runRec 3 4 4 9 == true && runRec 3 4 4 10 == false && runRec 3 4 4 11 == false)
#guard rep "measAdder record: slot 3n+(n-1) carries the BOTTOM cell (0), n = 3, operands (1,1)"
  (runRec 3 1 1 11 == true && runRec 3 1 1 9 == false)
#guard rep "measAdder coherence_at_n2 (RETIRED, §5a): the right-hand side is a genuine OFF-diagonal"
  ((List.range 6).any (fun k => adder_input_F 2 2 0 k != adder_input_F 2 0 0 k))
-- ⚠ …and both operand pairs are INSIDE `S`'s own domain, which is what makes it a failure of the
-- spec rather than a remark about states the spec never claimed.
#guard rep "measAdder coherence_at_n2 (RETIRED, §5a): both branches satisfy Encodes (0,0 and 2,2 at n = 2)"
  ([(0, 0), (2, 2)].all (fun p => (List.range 2).all (fun i =>
    adder_input_F 2 p.1 p.2 (read_idx i) == p.1.testBit i
      && adder_input_F 2 p.1 p.2 (target_idx i) == p.2.testBit i
      && adder_input_F 2 p.1 p.2 (carry_idx i) == false)))
-- ── `N` false at, second configuration: `n = 1` really is a DIFFERENT program, semantically ──
-- ⚠ These are the two facts the LIVE `n = 1` `N` line reads off
-- the term; the refutation itself is `c_eval`-level and cannot be `#guard`ed (`toBaseCom` is
-- noncomputable).  `Circ.denote` is exactly the rail that MISSES this, so it is not consulted.
-- ⚠⚠ THE LABEL ON THE FIRST OF THESE WAS FALSE, 2026-08-15.  It read "the carry wire 2 is a
-- self-control (CX 2 2, twice)" and the `CX 2 2` is GONE — the `ite (nonzero i)` guards in
-- `gidneyLast` / `gidneyMeasLastRev` fire at i = 0.  The COUNT it measured was still ≥ 4 for an
-- entirely different reason (the two X-basis releases each touch wire 2 four times), so the guard
-- kept passing while its name asserted a circuit feature that no longer exists — a guard whose
-- failure is not attributable to what it claims.  ⇒ replaced by the two facts that DO survive, each
-- stated so that only its own fact can make it fail.  ★ The absence of the self-loop needs NO guard:
-- `measAdder_n_one_is_degenerate` is the whole term by `rfl`, so `CX 2 2` is proved absent, not
-- sampled absent.  A `#guard` here would be strictly weaker than the theorem beside it.
#guard rep "measAdder N_false_at (n=1, LIVE): ONE carry, TWO measurements — the release runs twice"
  (Circ.costN? 0 envOne [] (elabProg envOne)
    == some ({ t := 7, toff := 1, cliff := 17, meas := 2 } : Cost))
-- ★ THE DEGENERACY, ISOLATED: at n = 1 there are TWO measurements against ONE Toffoli, and at every
-- width `W` admits the two counts are EQUAL.  That inequality is the whole content of the `n = 1`
-- disjunct on the `R` side, and it is stated as a comparison rather than as two magic numbers.
#guard rep "measAdder N_false_at (n=1, LIVE): meas > toff at n = 1, meas = toff at every n >= 2"
  (match Circ.costN? 0 envOne [] (elabProg envOne) with
   | some c => c.toff < c.meas
   | none => false)
#guard rep "measAdder R: one release per Toffoli at every W-admitted width"
  (sizes.all (fun n => match Circ.costN? 0 (E n) [] (elabProg (E n)) with
    | some c => c.toff == c.meas
    | none => false))
#guard rep "measAdder N_moves: 1 + 1 moves target wire 1"
  (adder_input_F 2 1 1 (target_idx 1) == false && runOut 2 1 1 (target_idx 1) == true)

/-! ## §8. THE VERIFIER GATE -/

#print axioms measAdder_cost_at_width_one
#print axioms measAdder_R_count_is_false_at_width_one
#print axioms measAdder_depth_at_width_one
#print axioms measAdder_depth_false_at_width_one
#print axioms measAdder_ops_at_width_one
#print axioms measAdder_ops_false_at_width_one
#print axioms measAdder_wires_at_width_one_escape
#print axioms measAdder_space_false_at_width_one
#print axioms measAdder_slots_at_width_one
#print axioms measAdder_slots_false_at_width_one
#print axioms measAdder_N_refuted_holds

-- ★★ NEW 2026-08-19 — THE ANTI-VACUITY COLUMN IS GATED TOO.  `cbOf`'s docstring explains why a
-- silently-uninhabited `W` is the largest failure mode this file has; these are the theorems that
-- close it, so they are on the gate rather than merely in the file.
#verify_clean FormalRV.QParamSpec.MeasAdder.cbOf_eq
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_recSep
-- ★ 2026-08-20 — the PIN that `W` still means what this file proves under, now that the three
-- clauses are read out of `Exercise/programs/MeasAdder.prog`.
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_W_eq
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_W_at
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_W_inhabited
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_W_false_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_W_false_at_dim_seven
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_Encodes_at_the_encoder
#verify_clean FormalRV.QParamSpec.MeasAdder.bandMix_succ_low
#verify_clean FormalRV.QParamSpec.MeasAdder.bandMix_two_peels_agree
#verify_clean FormalRV.QParamSpec.MeasAdder.lowerProg_def
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_A2_gives_zero_born_probability
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_n_one_is_degenerate
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_cost_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_R_count_is_false_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_depth_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_depth_false_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_ops_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_ops_false_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_wires_at_width_one_escape
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_space_false_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_slots_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_slots_false_at_width_one
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_N_refuted_holds
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdderSpec
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdderSpec_prog
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdderSpec_genv_and_fuel
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_S_on_the_circuit
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_R_at_every_env
#verify_clean FormalRV.QParamSpec.MeasAdder.measAdder_R_lines_are_one_circuit


end FormalRV.QParamSpec.MeasAdder
