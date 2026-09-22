/-
  FormalRV.Audit.Vanilla.SystemBounds.LeafPPM
  ───────────────────────────────────────────
  **THE PER-LEAF PPM TALLIES OF THE EMITTER, AND THE TIGHT SEAM TABLE THEY JUSTIFY.**
  (task W5-T19 of `SCR/design/FINAL.md` §I; the numbers it feeds are §G.2's interval ratio.)

  ## What this file is

  Every system-time bound in this lane prices a `.prog` COST VECTOR (`Cost`: `t`, `toff`, `cliff`,
  `rot`, `meas`) in PPMs — joint Pauli-product measurements, the only physical operation a
  lattice-surgery machine performs.  The conversion is a *seam table*: how many PPMs one unit of
  each cost column can hide.  Until now that table was SUPPLIED (`Model.lean`'s `seamsEmitter =
  ⟨6, 42, 8, 16, 1⟩`, §H R7 — "a wrong table gives a true theorem about the wrong machine").

  This file MEASURES it, as theorems, against the emitter's own lowering
  (`Circ.toQParamPPMAST`, `FormalRV/Descent/CoherentPPM.lean:731` — the function that wrote
  `FormalRV/Examples/Shor/50_Shor.qppm`), and draws the two consequences:

  * the **`toff` column is a DOUBLE COUNT.**  `Circ.costN?` prices one `CCX` as
    `{ t := 7, toff := 1 }` (`xCtrlCost 2` → `blocksCost (0,1)`, `QParam/GateLang.lean:1771`),
    and the emitter lowers that same `CCX` to **exactly 42** PPMs — which is `6 · 7`, i.e. the
    `t` column ALREADY pays for it.  So `perToff` may be **0**: `seamsTight = ⟨6, 0, 8, 16, 1⟩`.
  * the **per-T floor is 6, not 2.**  `Model.lean`'s `ppmFloor c = 2 * c.t + c.meas` charges the
    two unconditional measurements of a T-injection.  But the emitter's `injectTRot` gadget runs
    a `quarterRot` S-correction under `cond m[0]`, and `countsWith` counts a `.cond` body in
    full — so a positive injection is 4 PPMs and a negative one 6, and every `t` this program
    produces is negative (`rzRotSym` sets `neg := true`) or comes from a `CCX` (42 = 6 · 7).
    Hence `ppmFloor6 c = 6 * c.t + c.meas`, proved **leaf by leaf** below — and ⚠⚠ **NOT for the
    program**: see the third honesty pin in §5, which measures it FALSE at this lane's own witness.

  ## ⚠ THE SUBJECT IS THE LOWERING FUNCTION, NOT A COPIED LIST

  Every tally below is a closed equation whose left-hand side APPLIES the emitter
  (`Circ.toQParamPPMAST`) and the emitter's own counter (`QParamPPMAST.countsWith`,
  `CoherentPPM.lean:792`).  Nothing here transcribes a number from a `.qppm` file.  Delete the
  emitter and not one theorem in this file can be stated.

  ## ⚠ THE ROUTE IS `simp`, NOT `rfl` AND NOT `decide` — MEASURED

  `SCR/design/probes/artifact-first_leaf_factor.out`: `rfl` on `measOf (gateToPPM (.CCX a b t))`
  times out at 4 000 000 heartbeats, and `decide` is worse (and is forbidden in produced theorems
  anyway).  The working route, used throughout, is a STRUCTURAL RAIL: one `rfl` lemma per AST
  constructor (each on a term of size O(1)), then `simp` with a bounded, named unfolding set.
  The kernel then never whnf's the whole gadget tree.

  ⚠ That probe also asserted three tallies that are simply FALSE, and its `rfl` failures hid it:
  `measOf (rotToPPM q (rzRotSym q (.lit 2)))` is **6**, not 2 (`rzRotSym` builds `exp = k + 1`, so
  `k = 2` is a π/8 T-injection, and its `neg` bit is `true`), and at `k = 3` the exponent is 4, so
  the rotation becomes a `ppmRot` synthesis stub with **0** measurements, not 6.  See
  `rz_leaf_tallies_by_index` below, which states all four index classes.

  ## ⚠ THE `ctrlH` TALLY HAS TWO SUBJECTS, AND ONLY ONE OF THEM IS LOWERED

  Design §A.3's "ctrlH → 36" is `CtrlGadget.ctrlH cw q = ryNegC q ⨾ ctrl cw (Rz q 0) ⨾ ryPosC q`
  (`FormalRV/Descent/CtrlGadget.lean:151`) — the CONTROL-ELIMINATED form that `ctrlOneG`'s `.H`
  arm emits, which the emitter accepts and lowers to **36 PPMs and 2 magic states**
  (`ctrlH_ppm_tally`).  The RAW `ctrl _ (H _)` is a different term, and that one the emitter
  REFUSES (`ctrlH_emitter_refuses`: `Circ.toPPMPending` lowers `ctrl _ (Rz _ _)` natively and
  sends every other quantum control to `none`).  Nothing ever hands the emitter the raw form —
  control elimination runs first (`CtrlDescend.lean:131` guards the eliminated form `isSome`).
  ⚠ AND THE TWO ARE PRICED DIFFERENTLY: `Circ.cost?` charges the raw `ctrl a (H b)`
  `{ cliff := 2, rot := 4 }` (`hCtrlCost 1`), but the eliminated `CtrlGadget.ctrlH`
  `{ t := 2, cliff := 15 }` — the leaf bracket (`leafBracket_ctrlH`: 12 ≤ 36 ≤ 132) is stated
  against the LATTER, because that is the term that is lowered.  A previous version of this file
  called the tally "unwritable"; that claim was false and is withdrawn.

  ## What is NOT here

  * A CEILING AT ROTATION DEPTH ≥ 4.  `rotToPPM` sends those to a `ppmRot` SYNTHESIS STUB,
    which NAMES its resource (`tSynth[e]`) instead of carrying a circuit — so both its PPM
    count and its magic demand read 0 here (`rz_leaf_tallies_by_index`,
    `rz_leaf_synthesis_stub_hides_its_magic`).  That is an UNDER-count, not a bound; W5-T20's
    whole-program lift must carry the stub column separately or restrict to depth ≤ 3.
  * A WHOLE-PROGRAM statement.  These are LEAF facts.  Lifting them to
    `∀ env, (emitted PPM count) ≤ seamsTight.ops (shCEfree.eval env [])` is task W5-T20; until it
    lands, the RSA upper side stays labelled H on `hU1`.
  * ⚠⚠ **AND FOR `ppmFloor6` THE LIFT IS NOT MERELY MISSING — IT IS FALSE, AND IT FAILS ONE STEP
    ABOVE THE LEAF.**  A sum of per-leaf floors is not a floor for a SEQUENCE, because the
    emitter's Clifford merge runs ACROSS gate boundaries (the same pass that takes one `CCX` from
    46 to 42 *inside* a leaf also fires *between* leaves).  The minimal counterexample is TWO
    TOFFOLIS, and it is a theorem about the emitter itself with nothing transcribed:
    `Circ.cost? [] [] (CCX ⨾ CCX) = { t := 14, toff := 2 }`, so `ppmFloor6 = 84`, while the
    emitter emits exactly **80** — 42 + 42 − 4, one more cross-seam merge.  See
    `ppmFloor6_fails_at_two_toffolis` (§5c).  The same failure at program scale, on this lane's
    own numbers, is the arithmetic pin `ppmFloor6_is_not_a_program_floor_on_transcribed_literals`
    (§5d): `6 · 23274 + 4 = 139648` against the artifact's `Bridge.measC = 137920`, an overshoot
    of 1728 — ⚠ on TRANSCRIBED literals, hence the name.
    `Model.ppmFloor` (`2 · t + meas`) must remain the whole-program floor.

  ## ⚠⚠⚠ WHAT SURVIVES, IN ONE LINE

  **The CEILING half of T19 survives; the FLOOR half is REFUTED.**  `seamsTight = ⟨6,0,8,16,1⟩`
  is sound at every leaf of §4 and still covers the artifact at the witness — but only under the
  side condition `7 * c.toff ≤ c.t` (`seamsTight_is_only_sound_under_the_toffoli_t_invariant`),
  and only on the `t`/`toff`/`cliff`/`meas` columns: `perRot := 16` is bracketed against
  synthesis STUBS that score 0, so the `rot` column is UNVERIFIED (see `seamsTight`'s docstring).
  `ppmFloor6` is sound at a leaf and FALSE at two gates, so it may be consumed by NOTHING above a
  leaf, and in particular not by the lane's lower (time) bound.  The §G.2 "52 → 5.6" interval
  ratio is therefore only half realised: the ceiling drops (84 → 42 at a Toffoli), the floor
  cannot rise.

  ## How to verify it

      LEAN_NUM_THREADS=1 lake build FormalRV.Audit.Vanilla.SystemBounds.LeafPPM

  Every headline is followed by `#verify_clean`.  `#eval` / `#guard` live under the
  `COMPUTED, NOT VERIFIED` header at the end and are labelled as such.
-/
import FormalRV.Descent.CoherentPPM
import FormalRV.Descent.CtrlGadget
import FormalRV.Verifier.ProofGate

open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent

/-! ⚠ A NESTED NAMESPACE, DELIBERATELY.  `SystemBounds.Model` already declares a `SeamTable` in
`FormalRV.Audit.Vanilla.SystemBounds`; this file must build ALONE (it is a wave-5 task with no
dependencies), so it may not import `Model.lean` and may not shadow its names either.  The local
table's five fields are in the SAME ORDER as `Model.SeamTable`'s, so `⟨6, 0, 8, 16, 1⟩` is
*syntactically* transportable — ⚠ but NOT unconditionally SOUND there: zeroing `perToff` is valid
only under the side condition `7 * c.toff ≤ c.t` (every charged `toff` arrives with its seven
`t`s).  See `seamsTight_is_only_sound_under_the_toffoli_t_invariant`, which exhibits the cost
vector that breaks it.  ⚠⚠ And `ppmFloor6` is a LEAF floor that is FALSE for the program (banner). -/
namespace FormalRV.Audit.Vanilla.SystemBounds.LeafPPM

/-! ## §0. THE TWO COUNTERS, APPLIED TO THE EMITTER'S OWN OUTPUT

`QParamPPMAST.countsWith` returns a `PPMCounts` of `GExpr`s (the count stays symbolic in the
program's parameters).  A leaf's count is closed, so evaluating it in the empty environment loses
nothing — and `measOf`/`magicOf` are exactly the two columns the seam table and the magic demand
read. -/

/-- Joint Pauli-product MEASUREMENTS in a lowered term — the physical operation a merge performs,
and the quantity `SeamTable.ops` is a bound on. -/
def measOf (a : QParamPPMAST) : Nat := ((a.countsWith []).meas).eval [] []

/-- Distilled `|T⟩` states consumed — the factory demand.  ⚠ `|Y+⟩` is a stabiliser state and is
NOT counted (`MagicSpecies.isMagic`; `CoherentPPM.prepY_costs_no_magic`). -/
def magicOf (a : QParamPPMAST) : Nat := ((a.countsWith []).magicT).eval [] []

/-! ### §0a. THE STRUCTURAL RAIL — one `rfl` per constructor, each on a term of size O(1)

This is what replaces the `rfl` that times out: `simp` rewrites the gadget tree DOWNWARD with
these, so no single kernel reduction ever sees the whole term. -/

@[simp] theorem measOf_app (a b : QParamPPMAST) : measOf (.app a b) = measOf a + measOf b := rfl
@[simp] theorem measOf_measP (p : List PFactorS) (c : CSite) : measOf (.measP p c) = 1 := rfl
@[simp] theorem measOf_meas (q c : GExpr) : measOf (.meas q c) = 1 := rfl
@[simp] theorem measOf_frameP (p : List PFactorS) : measOf (.frameP p) = 0 := rfl
@[simp] theorem measOf_frameC (r : RotSym) : measOf (.frameC r) = 0 := rfl
@[simp] theorem measOf_cond (c : CSite) (b : QParamPPMAST) : measOf (.cond c b) = measOf b := rfl
@[simp] theorem measOf_embed (o : GExpr) (b : QParamPPMAST) : measOf (.embed o b) = measOf b := rfl
@[simp] theorem measOf_nop : measOf .nop = 0 := rfl
@[simp] theorem measOf_prepMagic (sp : MagicSpecies) (a : GExpr) :
    measOf (.prepMagic sp a) = 0 := by cases sp <;> rfl
@[simp] theorem measOf_ppmRot (n : Bool) (ax : List PFactorS) (e m al ah cl ch : GExpr) :
    measOf (.ppmRot n ax e m al ah cl ch) = 0 := rfl

@[simp] theorem magicOf_app (a b : QParamPPMAST) : magicOf (.app a b) = magicOf a + magicOf b := rfl
@[simp] theorem magicOf_measP (p : List PFactorS) (c : CSite) : magicOf (.measP p c) = 0 := rfl
@[simp] theorem magicOf_meas (q c : GExpr) : magicOf (.meas q c) = 0 := rfl
@[simp] theorem magicOf_frameP (p : List PFactorS) : magicOf (.frameP p) = 0 := rfl
@[simp] theorem magicOf_frameC (r : RotSym) : magicOf (.frameC r) = 0 := rfl
@[simp] theorem magicOf_cond (c : CSite) (b : QParamPPMAST) : magicOf (.cond c b) = magicOf b := rfl
@[simp] theorem magicOf_embed (o : GExpr) (b : QParamPPMAST) : magicOf (.embed o b) = magicOf b := rfl
@[simp] theorem magicOf_nop : magicOf .nop = 0 := rfl
@[simp] theorem magicOf_prepT (a : GExpr) : magicOf (.prepMagic .tState a) = 1 := rfl
@[simp] theorem magicOf_prepY (a : GExpr) : magicOf (.prepMagic .yState a) = 0 := rfl
/-- ⚠ A SYNTHESIS STUB'S MAGIC COLUMN IS AN EXPRESSION, NOT A CONSTANT: `.ppmRot` carries
`m` (the emitter writes `.idx "tSynth" exp`), so its demand is whatever that array says — and
in the empty environment an absent array reads 0.  See `rz_leaf_synthesis_stub_hides_its_magic`. -/
@[simp] theorem magicOf_ppmRot (n : Bool) (ax : List PFactorS) (e m al ah cl ch : GExpr) :
    magicOf (.ppmRot n ax e m al ah cl ch) = m.eval [] [] := rfl

/-! ## §1. THE TWO ROTATION GADGETS, AT EVERY WIRE AND EVERY SIGN

Both are ∀-quantified over the site expressions, the outcome slots and the whole `RotSym` —
nothing is specialised to a wire, so these are statements about the GADGET, not about one
occurrence of it. -/

/-- **A π/4 (S-type) rotation costs 2 PPMs**: the `|Y+⟩` gadget measures `P ⊗ Z[anc]` and then
`X[anc]`.  Its two corrections are frame updates, and the `r.neg` arm adds a third — all three
are `.frameP`, hence FREE.  ⚠ `|Y+⟩` is a stabiliser state: `magicOf` is 0. -/
theorem measOf_quarterRot (site : GExpr) (slot0 slot1 : Nat) (r : RotSym) :
    measOf (quarterRot site slot0 slot1 r) = 2 := by
  cases hneg : r.neg <;> simp [quarterRot, QParamPPMAST.seqAll, hneg]

theorem magicOf_quarterRot (site : GExpr) (slot0 slot1 : Nat) (r : RotSym) :
    magicOf (quarterRot site slot0 slot1 r) = 0 := by
  cases hneg : r.neg <;> simp [quarterRot, QParamPPMAST.seqAll, hneg]

/-- **A π/8 (T-type) rotation costs 4 PPMs POSITIVE and 6 NEGATIVE** — and this is the whole
reason `ppmFloor`'s per-T coefficient rises from 2 to 6.

Two of the measurements are the injection itself (`P ⊗ Z[anc]`, then `X[anc]`).  The other two —
four on the negative branch — come from the S-corrections, which are `quarterRot` GADGETS, not
frame updates, and `countsWith` counts a `.cond` body IN FULL (a resource ceiling: which arm
runs is not known until the outcome is).  ⚠ `rzRotSym` always sets `neg := true`, so every
parametric `Rz` in this artifact takes the 6 branch. -/
theorem measOf_injectTRot (site siteS siteSdag : GExpr) (r : RotSym) :
    measOf (injectTRot site siteS siteSdag r) = if r.neg then 6 else 4 := by
  cases hneg : r.neg <;> simp [injectTRot, QParamPPMAST.seqAll, hneg, measOf_quarterRot]

/-- One `|T⟩` per π/8 rotation, both signs.  The S-corrections consume `|Y+⟩`, which is free. -/
theorem magicOf_injectTRot (site siteS siteSdag : GExpr) (r : RotSym) :
    magicOf (injectTRot site siteS siteSdag r) = 1 := by
  cases hneg : r.neg <;> simp [injectTRot, QParamPPMAST.seqAll, hneg, magicOf_quarterRot]

/-! ### §1a. `rotToPPM` — the one rotation rule, at each exponent class

⚠ THE EXPONENT IS TESTED BY VALUE (`rotToPPM`'s own docstring): `e = 0` is a global phase and
disappears, `e = 1` is a Pauli and becomes a FRAME update, `e = 2` is the `|Y+⟩` gadget, `e = 3`
is the T-injection, and anything larger (or open) becomes a `ppmRot` synthesis stub whose PPM
count is 0 because the stub NAMES its resource instead of carrying its circuit. -/

/-- ⚠⚠ **THE LEMMAS ARE KEYED ON THE EXPONENT'S VALUE, NOT ON ITS SYNTAX, AND THAT IS FORCED.**
`rzRotSym q k` builds `exp = .add k (.lit 1)` and `cpRungSym k a b` builds `.add k (.lit 2)`, so a
`⟨_, .lit 3, _⟩` pattern matches NEITHER of the two rotation builders this artifact actually uses
— `rotToPPM`'s own docstring records that matching the constructor misclassified 495 of the
corpus's rotations.  Each lemma below therefore takes `closedE` and the evaluated exponent as
hypotheses, which `simp` discharges from the same unfolding set. -/
theorem measOf_rotToPPM_phase (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 0) :
    measOf (rotToPPM site r) = 0 := by
  simp [rotToPPM, hclosed, hexp]

theorem measOf_rotToPPM_pauli (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 1) :
    measOf (rotToPPM site r) = 0 := by
  simp [rotToPPM, hclosed, hexp]

theorem measOf_rotToPPM_quarter (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 2) :
    measOf (rotToPPM site r) = 2 := by
  simp [rotToPPM, hclosed, hexp, measOf_quarterRot]

theorem measOf_rotToPPM_inject (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 3) :
    measOf (rotToPPM site r) = if r.neg then 6 else 4 := by
  simp [rotToPPM, hclosed, hexp, measOf_injectTRot]

theorem magicOf_rotToPPM_phase (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 0) :
    magicOf (rotToPPM site r) = 0 := by
  simp [rotToPPM, hclosed, hexp]

theorem magicOf_rotToPPM_pauli (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 1) :
    magicOf (rotToPPM site r) = 0 := by
  simp [rotToPPM, hclosed, hexp]

theorem magicOf_rotToPPM_quarter (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 2) :
    magicOf (rotToPPM site r) = 0 := by
  simp [rotToPPM, hclosed, hexp, magicOf_quarterRot]

theorem magicOf_rotToPPM_inject (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 3) :
    magicOf (rotToPPM site r) = 1 := by
  simp [rotToPPM, hclosed, hexp, magicOf_injectTRot]

/-- ⚠⚠ **THE SYNTHESIS STUB EMITS NO MEASUREMENT AT ALL — AND THAT IS AN UNDER-COUNT, NOT A
DISCOUNT.**  At exponent 4 (the first depth finer than `T`) `rotToPPM` falls to `ppmRotSynth`,
which NAMES the resource the rotation would need (`.idx "tSynth" exp`) instead of carrying the
circuit that supplies it.  So `measOf` reads 0 — a ceiling stated over an artifact containing such
rotations is bounding a term that is missing its own body.  Stated here so the depth-4 leaves in
§4a can be closed HONESTLY (the bracket holds, and holds vacuously on the right), and so the
under-count is a named lemma rather than an accident of `simp`. -/
theorem measOf_rotToPPM_synth (site : GExpr) (r : RotSym)
    (hclosed : closedE r.exp = true) (hexp : r.exp.eval [] [] = 4) :
    measOf (rotToPPM site r) = 0 := by
  simp [rotToPPM, hclosed, hexp, ppmRotSynth]

/-! ### §1b. ⚠ THE PROBE'S `Rz` TALLIES WERE FALSE — ALL FOUR INDEX CLASSES, STATED

`SCR/design/probes/artifact-first_leaf_factor.lean` asserted 2 PPMs at `k = 2` and 6 at `k = 3`,
and its own `rfl` failures (whnf timeout at 4 000 000 heartbeats) hid that both are wrong.  The
reason is a SHIFT: `rzRotSym q k` builds `exp = k + 1`, so the gate index and the rotation depth
are off by one, and `rzRotSym` sets `neg := true` unconditionally, which costs two more PPMs at
the T class.  The corrected row is stated here for every class the shift produces. -/

/-- ★★ **THE `Rz` LEAF AT EVERY INDEX CLASS** — 0 / 2 / 6 / 0 PPMs at `k = 0, 1, 2, 3`, at EVERY
wire (the statement is ∀-quantified over the site).

    k = 0  →  exp 1   Pauli `Z`               →  a FRAME update, 0 PPMs
    k = 1  →  exp 2   `S`, π/4                →  the `|Y+⟩` gadget, 2 PPMs
    k = 2  →  exp 3   `T`, π/8, NEGATIVE      →  injection + two S-corrections, 6 PPMs
    k = 3  →  exp 4   finer than `T`          →  a `ppmRot` SYNTHESIS STUB, 0 PPMs

⚠ THE LAST ROW IS NOT A DISCOUNT.  A stub NAMES its synthesis resource (`tSynth[e]`) instead of
carrying a circuit, so a PPM count taken over an artifact that contains `k ≥ 3` rotations is an
UNDER-count, not a bound.  `rz_leaf_synthesis_stub_hides_its_magic` pins the same hole on the magic
column.  Consequence for W5-T20: the whole-program lift may NOT read this column as a ceiling; the
`.prog` rotations at depth ≥ 4 must be carried separately or the artifact restricted to `k ≤ 2`. -/
theorem rz_leaf_tallies_by_index (q : GExpr) :
    measOf (rotToPPM q (rzRotSym q (.lit 0))) = 0
      ∧ measOf (rotToPPM q (rzRotSym q (.lit 1))) = 2
      ∧ measOf (rotToPPM q (rzRotSym q (.lit 2))) = 6
      ∧ measOf (rotToPPM q (rzRotSym q (.lit 3))) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [rotToPPM, rzRotSym, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ppmRotSynth,
          measOf_quarterRot, measOf_injectTRot]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.rz_leaf_tallies_by_index

/-- NEGATIVE CONTROL for the row above, on the emitter's own lowering: the value the probe
asserted at `k = 2` is REFUTED.  A tally that could not refuse a wrong number would say nothing,
and this one refuses the number a previous measurement actually reported. -/
theorem rz_leaf_at_index_two_refuses_the_probes_two (q : GExpr) :
    ¬ (measOf (rotToPPM q (rzRotSym q (.lit 2))) = 2) := by
  rw [(rz_leaf_tallies_by_index q).2.2.1]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.rz_leaf_at_index_two_refuses_the_probes_two

/-- ⚠⚠ **THE SYNTHESIS STUB HIDES ITS MAGIC DEMAND TOO.**  At `k = 2` the leaf consumes one `|T⟩`;
at `k = 3` the emitter writes `.ppmRot … (.idx "tSynth" exp) …`, whose magic column is an ARRAY
LOOKUP — and in the empty environment that array is absent, so it evaluates to 0.  This is the
same under-count `CONTEXT.md` records for `costOf (lowerAt shQppm env 23)` (`magicT = 0`), now
localised to the leaf that causes it.  A factory bound may not read this column at depth ≥ 4. -/
theorem rz_leaf_synthesis_stub_hides_its_magic (q : GExpr) :
    magicOf (rotToPPM q (rzRotSym q (.lit 2))) = 1
      ∧ magicOf (rotToPPM q (rzRotSym q (.lit 3))) = 0 := by
  refine ⟨?_, ?_⟩ <;>
    simp [rotToPPM, rzRotSym, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, ppmRotSynth, magicOf_injectTRot]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.rz_leaf_synthesis_stub_hides_its_magic

/-! ## §2. THE LEAVES OF `50_Shor.prog`, LOWERED BY THE EMITTER ITSELF

⚠ THE WIRES ARE NAMED, AND THE 46 → 42 MERGE DOES NOT DEPEND ON THEIR DISTINCTNESS — MEASURED.
The emitter's Clifford-merge pass (`RotMerge.mergeCliffords`) is handed the gate's own distinctness
witness (`Circ.runDistinct`), but the only pairs it merges INSIDE one `CCX` are equal-kind `Z`/`Z`
factors on the same wire, for which `PauliAlgebra.sameWireD?` asks no wire question at all.  So
the merge fires with the EMPTY witness too (`ccx_merge_is_witness_independent` below: 42 with
`mergeCliffords []`), and on the degenerate operand list `CCX a a t` (the verifier's probe).  The
witness matters only for MIXED pairs (`X` against `Z` on possibly-equal wires), which do not arise
within one Toffoli.  An earlier version of this docstring called the witness load-bearing here; it
is not. -/

abbrev wireA : GExpr := .var "a"
abbrev wireB : GExpr := .var "b"
abbrev wireT : GExpr := .var "t"

/-- `o = some (o.getD d)` when `o` is inhabited — the one bridge that lets a tally be stated as a
plain equation `measOf (ccxToPPM …) = 42` while STILL proving the emitter did not refuse. -/
theorem eq_some_getD_of_isSome {α : Type} {o : Option α} {d : α} (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o with
  | none => simp at h
  | some x => simp

/-- **THE EMITTER'S LOWERING OF ONE TOFFOLI.**  ⚠ `.nop` is never the answer — `ccx_not_refused`
below proves the `Option` is inhabited, and `ccx_is_the_emitters_output` re-exports the equation
in the un-defaulted form. -/
def ccxToPPM (a b t : GExpr) : QParamPPMAST := (Circ.toQParamPPMAST (.CCX a b t)).getD .nop

/-- **THE EMITTER'S LOWERING OF ONE `T` GATE** — `Rz q 2`, the index convention of `rzCost`. -/
def tToPPM (q : GExpr) : QParamPPMAST := (Circ.toQParamPPMAST (.Rz q (.lit 2))).getD .nop

/-- **THE EMITTER'S LOWERING OF ONE COHERENT CONTROLLED-`Rz` AT INDEX 1** — `cpRungSym`'s three
`Z`-type rotations at depth 3.  This is the IQFT ladder's rung. -/
def crz1ToPPM (a b : GExpr) : QParamPPMAST :=
  (Circ.toQParamPPMAST (.ctrl a (.Rz b (.lit 1)))).getD .nop

/-- **THE EMITTER'S LOWERING OF ONE CONTROL-ELIMINATED CONTROLLED-`H`** — `CtrlGadget.ctrlH cw q =
ryNegC q ⨾ ctrl cw (Rz q 0) ⨾ ryPosC q` (`CtrlGadget.lean:151`), the term `ctrlOneG`'s `.H` arm
produces.  ⚠ This is the subject of design §A.3's "ctrlH → 36"; the RAW `ctrl cw (H q)` is a
different term that the emitter refuses (`ctrlH_emitter_refuses`). -/
def ctrlHToPPM (cw q : GExpr) : QParamPPMAST :=
  (Circ.toQParamPPMAST (CtrlGadget.ctrlH cw q)).getD .nop

theorem ccx_not_refused (a b t : GExpr) :
    (Circ.toQParamPPMAST (.CCX a b t)).isSome = true := by
  simp [Circ.toQParamPPMAST, Circ.toPPMPending]

theorem t_not_refused (q : GExpr) :
    (Circ.toQParamPPMAST (.Rz q (.lit 2))).isSome = true := by
  simp [Circ.toQParamPPMAST, Circ.toPPMPending]

theorem crz1_not_refused (a b : GExpr) :
    (Circ.toQParamPPMAST (.ctrl a (.Rz b (.lit 1)))).isSome = true := by
  simp [Circ.toQParamPPMAST, Circ.toPPMPending]

theorem ccx_is_the_emitters_output (a b t : GExpr) :
    Circ.toQParamPPMAST (.CCX a b t) = some (ccxToPPM a b t) :=
  eq_some_getD_of_isSome (ccx_not_refused a b t)

theorem t_is_the_emitters_output (q : GExpr) :
    Circ.toQParamPPMAST (.Rz q (.lit 2)) = some (tToPPM q) :=
  eq_some_getD_of_isSome (t_not_refused q)

theorem crz1_is_the_emitters_output (a b : GExpr) :
    Circ.toQParamPPMAST (.ctrl a (.Rz b (.lit 1))) = some (crz1ToPPM a b) :=
  eq_some_getD_of_isSome (crz1_not_refused a b)

/-- The eliminated controlled-`H` is ACCEPTED by the emitter — every wire, no side condition.  This
is the statement a previous version of this file wrongly denied. -/
theorem ctrlH_not_refused (cw q : GExpr) :
    (Circ.toQParamPPMAST (CtrlGadget.ctrlH cw q)).isSome = true := by
  simp [Circ.toQParamPPMAST, Circ.toPPMPending, CtrlGadget.ctrlH, CtrlGadget.ryNegC,
        CtrlGadget.ryPosC, CtrlGadget.sGateC, CtrlGadget.tGateC]

theorem ctrlH_is_the_emitters_output (cw q : GExpr) :
    Circ.toQParamPPMAST (CtrlGadget.ctrlH cw q) = some (ctrlHToPPM cw q) :=
  eq_some_getD_of_isSome (ctrlH_not_refused cw q)

/-! ### §2a. THE FOUR HEADLINE TALLIES -/

set_option maxHeartbeats 2000000 in
/-- ★★★ **ONE TOFFOLI IS 42 PPMs AND 7 MAGIC STATES.**

42 = 6 · 7, and `Circ.costN?` prices this same `CCX` as `{ t := 7, toff := 1 }`.  So the `t`
column alone already pays for the whole Toffoli and the seam table's `perToff` is a DOUBLE
COUNT — this equation is the entire justification for `seamsTight.perToff = 0`.

Where the 42 comes from: `gateRotsSym (.CCX a b t) = hRotsSym t ++ cczRotsSym a b t ++ hRotsSym t`
— 6 π/4 rotations (2 PPMs each) and 7 π/8 rotations (4 positive, 3 negative: 4·4 + 3·6 = 34), so
the LEAF-LOCAL rule `gateToPPM` gives 46.  The emitter's Clifford merge then pairs the third
`Z[t]` of the first `H` with the first `Z[t]` of the second `H` — they are separated only by
`Z`-type rotations, which commute — collapsing two `quarterRot` gadgets (4 PPMs) into one Pauli
FRAME update.  46 − 4 = 42.  See `ccx_leaf_local_rule_is_looser` for the 46. -/
theorem ccx_ppm_tally :
    measOf (ccxToPPM wireA wireB wireT) = 42 ∧ magicOf (ccxToPPM wireA wireB wireT) = 7 := by
  constructor <;>
    simp [ccxToPPM, Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.empty, PendingRun.emptyAt,
          PendingRun.push, PendingRun.flush, PendingRun.flushAt, QParamPPMAST.appS,
          Circ.runDistinct, gateRotsSym, hRotsSym, cczRotsSym,
          RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
          RotMerge.findPartner, RotMerge.mergeableAt,
          PauliAlgebra.commutesDExact, PauliAlgebra.commutesD?, PauliAlgebra.factorAntiD?,
          PauliAlgebra.sameWireD?, PauliAlgebra.knownDistinct,
          rotsToPPMFrom, rotAncSlots, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
          measOf_rotToPPM_pauli, measOf_rotToPPM_quarter, measOf_rotToPPM_inject,
          magicOf_rotToPPM_pauli, magicOf_rotToPPM_quarter, magicOf_rotToPPM_inject]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ccx_ppm_tally

set_option maxHeartbeats 2000000 in
/-- ⚠ **THE 46 → 42 MERGE NEEDS NO DISTINCTNESS WITNESS** — the same Toffoli rotation list, merged
under the EMPTY witness, still lowers to 42.  So the §2 wires being named and distinct is a
convenience of statement, not a hypothesis the tally rests on: within one `CCX` the merge only
pairs equal-kind `Z`/`Z` factors, and `PauliAlgebra.sameWireD?` decides those without consulting
the witness.  (The verifier's probe measured the same 42 on the degenerate `CCX a a t`.) -/
theorem ccx_merge_is_witness_independent :
    measOf (rotsToPPMFrom (.lit 0)
              (RotMerge.mergeCliffords [] (gateRotsSym (.CCX wireA wireB wireT)))).1 = 42 := by
  simp [gateRotsSym, hRotsSym, cczRotsSym,
        RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
        RotMerge.findPartner, RotMerge.mergeableAt,
        PauliAlgebra.commutesDExact, PauliAlgebra.commutesD?, PauliAlgebra.factorAntiD?,
        PauliAlgebra.sameWireD?, PauliAlgebra.knownDistinct,
        rotsToPPMFrom, rotAncSlots, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
        measOf_rotToPPM_pauli, measOf_rotToPPM_quarter, measOf_rotToPPM_inject]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ccx_merge_is_witness_independent

set_option maxHeartbeats 800000 in
/-- ★★★ **ONE `T` GATE IS 6 PPMs AND 1 MAGIC STATE** — the coefficient `ppmFloor6` is named for.

`rzRotSym q 2` builds `⟨neg := true, exp := 2 + 1, [Z q]⟩`, so a `T` is a NEGATIVE π/8 rotation:
the injection (2 PPMs), its `cond`-gated S-correction (2) and the unconditional S† the negative
branch adds (2).  `Model.lean`'s `ppmFloor` charges 2 of those 6. -/
theorem t_ppm_tally : measOf (tToPPM wireA) = 6 ∧ magicOf (tToPPM wireA) = 1 := by
  constructor <;>
    simp [tToPPM, Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.empty, PendingRun.emptyAt,
          PendingRun.push, PendingRun.flush, PendingRun.flushAt, QParamPPMAST.appS,
          Circ.runDistinct, rzRotSym,
          RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
          RotMerge.mergeableAt,
          rotsToPPMFrom, rotAncSlots, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
          measOf_rotToPPM_inject, magicOf_rotToPPM_inject]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.t_ppm_tally

set_option maxHeartbeats 800000 in
/-- ★★★ **ONE COHERENT CONTROLLED-`Rz` AT INDEX 1 IS 16 PPMs AND 3 MAGIC STATES.**

`cpRungSym 1 a b` is three `Z`-type π/8 rotations with signs `−, −, +`: 6 + 6 + 4 = 16.

⚠⚠ **AND THE MAGIC COLUMN IS A FINDING.**  `Circ.cost?` prices this leaf `{ t := 2, cliff := 2 }`
(`crzCost 1` = two `rzCost 2` plus two CNOTs — the ABC identity
`CRz(θ) = Rz(θ/2)·CX·Rz(−θ/2)·CX`).  The emitter does NOT use that identity; it uses the coherent
three-rotation rung, which consumes **3** magic states.  So `magicDemand c = c.t + c.rot`
(`Model.lean` §A.3) UNDER-counts this leaf by one, in the bad direction for an upper bound.  The
seam table is unaffected — `seamsTight.ops { t := 2, cliff := 2 } = 28 ≥ 16` — but any factory
bound that reads `magicDemand` must carry this leaf's excess.  Pinned as
`crz1_magic_exceeds_the_cost_column`. -/
theorem crz1_ppm_tally :
    measOf (crz1ToPPM wireA wireB) = 16 ∧ magicOf (crz1ToPPM wireA wireB) = 3 := by
  constructor <;>
    simp [crz1ToPPM, Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.empty, PendingRun.emptyAt,
          PendingRun.push, PendingRun.flush, PendingRun.flushAt, QParamPPMAST.appS,
          Circ.runDistinct, cpRungSym,
          RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
          RotMerge.mergeableAt,
          rotsToPPMFrom, rotAncSlots, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
          measOf_rotToPPM_inject, magicOf_rotToPPM_inject]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.crz1_ppm_tally

set_option maxHeartbeats 4000000 in
/-- ★★★ **ONE CONTROL-ELIMINATED CONTROLLED-`H` IS 36 PPMs AND 2 MAGIC STATES** — design §A.3's
fourth tally, on the term that is actually lowered.

`CtrlGadget.ctrlH cw q = ryNegC q ⨾ ctrl cw (Rz q 0) ⨾ ryPosC q`: two `Ry(±π/4)` conjugations
(`S† · H · T^(†) · H · S`, `CtrlGadget.lean:135-141`) around a native `CZ` rung
(`cpRungSym 0`: three `Z`-type π/4 rotations, exponent `0 + 2`).  The one `T†` and the one `T`
(the latter spelled `Z·S†·T†`) are the 2 magic states; everything else is π/4 or Pauli, and the
straight-line merge (`RotMerge.mergeCliffords`) runs across the whole gadget.

⚠ WHICH PRICE THE BRACKET USES.  `Circ.cost?` prices THIS term `{ t := 2, cliff := 15 }` (so
`ppmFloor6 = 12 ≤ 36 ≤ 132 = seamsTight.ops`, `leafBracket_ctrlH`), but prices the RAW
`ctrl cw (H q)` `{ cliff := 2, rot := 4 }` (`hCtrlCost 1`; `seamsTight.ops = 80 ≥ 36` too).  The two
prices are NOT the same vector; a consumer citing "ctrlH → 36" must say which term it means.
For `50_Shor` it does not matter: the `.prog` has no `H` under `ctrl` (its only `H` is `nparH`),
so neither price is exercised by this artifact. -/
theorem ctrlH_ppm_tally :
    measOf (ctrlHToPPM wireA wireB) = 36 ∧ magicOf (ctrlHToPPM wireA wireB) = 2 := by
  constructor <;>
    simp [ctrlHToPPM, CtrlGadget.ctrlH, CtrlGadget.ryNegC, CtrlGadget.ryPosC, CtrlGadget.sGateC,
          CtrlGadget.tGateC,
          Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.empty, PendingRun.emptyAt,
          PendingRun.push, PendingRun.flush, PendingRun.flushAt, QParamPPMAST.appS,
          Circ.runDistinct, hRotsSym, rzRotSym, cpRungSym,
          RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
          RotMerge.findPartner, RotMerge.mergeableAt,
          PauliAlgebra.commutesDExact, PauliAlgebra.commutesD?, PauliAlgebra.factorAntiD?,
          PauliAlgebra.sameWireD?, PauliAlgebra.knownDistinct,
          rotsToPPMFrom, rotAncSlots, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
          measOf_rotToPPM_pauli, measOf_rotToPPM_quarter, measOf_rotToPPM_inject,
          magicOf_rotToPPM_pauli, magicOf_rotToPPM_quarter, magicOf_rotToPPM_inject]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ctrlH_ppm_tally

/-- ★★ **THE RAW `ctrl (H)` IS REFUSED — AND THAT IS NOT THE `ctrlH` TALLY'S SUBJECT.**

`Circ.toPPMPending`'s run set matches `.ctrl a (.Rz b k)` and nothing else; every other quantum
control falls to `| .ctrl _ _ => none`, because `Gate.ctrlBy` cannot express it and costing the
body unchanged would be a silent under-count.  This is a fact about the emitter's INPUT LANGUAGE,
not a missing tally: the eliminated form `CtrlGadget.ctrlH` is what the descent hands the emitter
(`ctrlOneG`'s `.H` arm, `CtrlGadget.lean:218`), it is accepted (`ctrlH_not_refused`), and it is
the 36 of `ctrlH_ppm_tally`.  ⚠ A previous version of this docstring presented THIS theorem as the
"replacement" for `ctrlH_ppm_tally` on the grounds that "there is no such lowering"; that was
false.  The theorem stays because it says which of the two `ctrlH` terms the emitter can see. -/
theorem ctrlH_emitter_refuses (a q : GExpr) :
    Circ.toQParamPPMAST (.ctrl a (.H q)) = none := by
  simp [Circ.toQParamPPMAST, Circ.toPPMPending]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ctrlH_emitter_refuses

/-- The raw and the eliminated `ctrlH` are DIFFERENT inputs to the emitter, and the file is not
confusing them: one is `none`, the other is `some` — stated on the same wires, side by side. -/
theorem ctrlH_raw_and_eliminated_differ_at_the_emitter :
    Circ.toQParamPPMAST (.ctrl wireA (.H wireB)) = none
      ∧ Circ.toQParamPPMAST (CtrlGadget.ctrlH wireA wireB) = some (ctrlHToPPM wireA wireB) :=
  ⟨ctrlH_emitter_refuses _ _, ctrlH_is_the_emitters_output _ _⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ctrlH_raw_and_eliminated_differ_at_the_emitter

/-! ### §2b. THE ANTI-VACUITY CONTROLS FOR §2a

⚠ `#verify_clean` cannot see vacuity.  Each tally above is an equation on a NUMBER, so the way it
could be empty is that the number is wrong-but-unfalsifiable, or that the lowering is the zero
function.  Both are excluded here, on the same subject term.

⚠ A THIRD WAY, AND THE ONE THAT WOULD VOID THE WHOLE FILE: the `simp` rail could be closing goals
rather than computing counts.  That is excluded by
`ccx_tally_route_recomputes_and_refuses_the_wrong_numbers` at the end of this section, whose
should-FAIL half was measured outside the tree. -/

set_option maxHeartbeats 2000000 in
/-- NEGATIVE CONTROL: the Toffoli tally REFUSES the neighbouring value, so the 42 is not an
off-by-one that nothing would have caught.

⚠ THIS ONE THEOREM DOES NOT ALSO EXCLUDE A COLLAPSED LOWERING — the ZERO function satisfies
`¬ (… = 41)` too.  That case is excluded by `leaf_lowerings_are_nonzero` below, and the coefficient
itself is pinned from both sides by `perT_cannot_be_five` and
`ppmFloor_coefficient_cannot_be_seven`.  The three together are the anti-vacuity set; this one
alone is not. -/
theorem ccx_ppm_tally_refuses_41 : ¬ (measOf (ccxToPPM wireA wireB wireT) = 41) := by
  rw [ccx_ppm_tally.1]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ccx_ppm_tally_refuses_41

/-- NEGATIVE CONTROL: the lowering is not the zero function, on all four tallied leaf shapes at
once (and the Toffoli's magic column is not zero either). -/
theorem leaf_lowerings_are_nonzero :
    0 < measOf (ccxToPPM wireA wireB wireT) ∧ 0 < measOf (tToPPM wireA)
      ∧ 0 < measOf (crz1ToPPM wireA wireB) ∧ 0 < measOf (ctrlHToPPM wireA wireB)
      ∧ 0 < magicOf (ccxToPPM wireA wireB wireT) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ccx_ppm_tally.1]; decide
  · rw [t_ppm_tally.1]; decide
  · rw [crz1_ppm_tally.1]; decide
  · rw [ctrlH_ppm_tally.1]; decide
  · rw [ccx_ppm_tally.2]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.leaf_lowerings_are_nonzero

set_option maxHeartbeats 2000000 in
/-- ★★★ **THE STRONG NEGATIVE CONTROL: THE `simp` RAIL ITSELF DISCRIMINATES — MEASURED.**

Every control above is DERIVED (`rw [ccx_ppm_tally.1]; decide`), so each one tests the arithmetic
`42 ≠ 41` and not the ROUTE that produced the 42.  A rail that closed any numeric goal handed to
it would make all of them, and every tally in this file, worthless.  This theorem re-runs the
tally's own `simp` set from scratch against the WRONG numbers, in the refutation direction: the
rail must reduce `measOf (ccxToPPM …)` to a numeral and find it different, or nothing here closes.

⚠ MEASURED, NOT ARGUED.  The complementary should-FAIL experiment was run outside the tree
(`SCR/verify/T19R_shouldfail.lean`, output `SCR/build/T19R_shouldfail.out`, EXIT = 1): stating
`measOf (ccxToPPM …) = 41`, `magicOf (ccxToPPM …) = 6` and `measOf twoCCXppm = 84` and attacking
each with the EXACT simp set of `ccx_ppm_tally` / `ppmFloor6_fails_at_two_toffolis` leaves
`⊢ False` in all three cases — the rail computes the count to a numeral and then refutes.  It does
not close goals it was not given.  A failing `example` cannot live in a file another task imports,
so the passing half is stated here and the failing half is cited. -/
theorem ccx_tally_route_recomputes_and_refuses_the_wrong_numbers :
    ¬ (measOf (ccxToPPM wireA wireB wireT) = 41)
      ∧ ¬ (magicOf (ccxToPPM wireA wireB wireT) = 6) := by
  constructor <;>
    simp [ccxToPPM, Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.empty, PendingRun.emptyAt,
          PendingRun.push, PendingRun.flush, PendingRun.flushAt, QParamPPMAST.appS,
          Circ.runDistinct, gateRotsSym, hRotsSym, cczRotsSym,
          RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
          RotMerge.findPartner, RotMerge.mergeableAt,
          PauliAlgebra.commutesDExact, PauliAlgebra.commutesD?, PauliAlgebra.factorAntiD?,
          PauliAlgebra.sameWireD?, PauliAlgebra.knownDistinct,
          rotsToPPMFrom, rotAncSlots, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
          measOf_rotToPPM_pauli, measOf_rotToPPM_quarter, measOf_rotToPPM_inject,
          magicOf_rotToPPM_pauli, magicOf_rotToPPM_quarter, magicOf_rotToPPM_inject]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ccx_tally_route_recomputes_and_refuses_the_wrong_numbers

/-! ## §3. THE TIGHT SEAM TABLE, AND THE PER-T FLOOR OF 6 -/

/-- PPMs (merges) per `.prog` cost column.  ⚠ FIELD ORDER IS `Model.SeamTable`'s, so an instance
written here is syntactically transportable there — but a table with `perToff = 0` may be
transported ONLY together with the hypothesis `7 * c.toff ≤ c.t`
(`seamsTight_is_only_sound_under_the_toffoli_t_invariant`). -/
structure LeafSeamTable where
  /-- Merges per `t` (π/8 site). -/
  perT : Nat
  /-- Merges per `toff`. -/
  perToff : Nat
  /-- Merges per `cliff`. -/
  perCliff : Nat
  /-- Merges per `rot`. -/
  perRot : Nat
  /-- Merges per terminal `measure`. -/
  perMeas : Nat
deriving Repr, DecidableEq

/-- The serial PPM count of a cost vector under a seam table. -/
def LeafSeamTable.ops (S : LeafSeamTable) (c : Cost) : Nat :=
  S.perT * c.t + S.perToff * c.toff + S.perCliff * c.cliff + S.perRot * c.rot + S.perMeas * c.meas

/-- ★★★ **THE TIGHT TABLE.**  `perToff := 0` because `ccx_ppm_tally` shows the `t` column already
pays 6 · 7 = 42 for the Toffoli it is charged alongside.  Every other column keeps the incumbent
`seamsEmitter` value, each now backed by a leaf theorem in §4.

⚠⚠ **`perToff := 0` CARRIES AN UNSTATED SIDE CONDITION, AND IT IS STATED HERE.**  Dropping the
`toff` column is safe only when every charged `toff` arrives WITH its seven `t`s, i.e. when
`7 * c.toff ≤ c.t`.  A `toff`-heavy, `t`-light vector breaks it outright — see
`seamsTight_is_only_sound_under_the_toffoli_t_invariant`, which shows
`seamsTight.ops { toff := 1 } = 0` against a leaf that emits 42 PPMs.  This lane's witness DOES
satisfy the invariant, but with only 6 units of slack: `7 · 3324 = 23268 ≤ 23274 = t`
(`#guard` under the COMPUTED header).  Any transport of this table to `Model.SeamTable` must carry
the hypothesis.

⚠⚠ **`perRot := 16` IS UNVERIFIED — THE `rot` COLUMN IS BRACKETED AGAINST NOTHING.**  The only
leaves that charge `rot` (`Rz _ 3`, `ctrl _ (Rz _ 2)` in §4a) lower to a `ppmRot` SYNTHESIS STUB
that `countsWith` scores at 0 measurements and 0 magic (`measOf_rotToPPM_synth`,
`rz_leaf_synthesis_stub_hides_its_magic`), so ANY `perRot ≥ 0` passes the leaf bracket there.  16
is the incumbent `seamsEmitter` value carried forward, not a measurement; this file has no
synthesis-budget lemma to measure it against.  The ceiling is therefore verified on the
`t` / `toff` / `cliff` / `meas` columns only, and a consumer must treat the `rot` column as
SUPPLIED (design §H R7) until a lowering of the stub exists. -/
def seamsTight : LeafSeamTable := ⟨6, 0, 8, 16, 1⟩

/-- The incumbent supplied table (`Model.seamsEmitter`), kept here ONLY so the tightening can be
stated as a theorem rather than asserted in prose. -/
def seamsEmitterLoose : LeafSeamTable := ⟨6, 42, 8, 16, 1⟩

/-- ★★★ **THE RAISED PER-LEAF FLOOR — A LEAF STATEMENT ONLY.**  `Model.ppmFloor` charges 2 PPMs
per `t`; §1 shows the emitter's own T-injection is 4 positive / 6 negative, and §4 shows every
`t`-bearing leaf this artifact contains emits at least 6 PPMs per unit of that leaf's own `t`.

⚠⚠ **IT IS FALSE THE MOMENT TWO GATES MEET — MEASURED ON THE EMITTER, NOT FEARED.**  Two `CCX`
gates in sequence are priced `{ t := 14, toff := 2 }` (floor6 = 84) and the emitter emits **80**,
because `RotMerge.mergeCliffords` runs ACROSS the seam between them exactly as it does inside one
gate (46 → 42).  A sum of per-leaf floors is not a floor for their concatenation, and the deficit
grows with the number of seams: at this lane's witness it is 1728 (`139648` demanded against the
artifact's `137920`).  Do NOT substitute this for `Model.ppmFloor` in any lower (time) bound.
See `ppmFloor6_fails_at_two_toffolis` (§5c, the refutation proper) and
`ppmFloor6_is_not_a_program_floor_on_transcribed_literals` (§5d, the same failure at program
scale, on transcribed literals). -/
def ppmFloor6 (c : Cost) : Nat := 6 * c.t + c.meas

/-- The incumbent floor (`Model.ppmFloor`), for the comparison theorem only. -/
def ppmFloor2 (c : Cost) : Nat := 2 * c.t + c.meas

/-- The tight table is nowhere larger than the incumbent, and the raised floor is nowhere smaller:
the interval can only shrink.  (This is the shape of the §G.2 claim "52 → ≈ 5.6".)

⚠ THIS IS A FACT ABOUT THE TWO FORMULAS, NOT A LICENCE TO SWAP THEM IN.  An interval that shrinks
may shrink PAST the truth, and above one leaf this one does: see `ppmFloor6_fails_at_two_toffolis`
(and, at program scale on transcribed literals,
`ppmFloor6_is_not_a_program_floor_on_transcribed_literals`).  The shrink is sound leaf by leaf (§4)
and there only. -/
theorem tightening_shrinks_the_interval (c : Cost) :
    seamsTight.ops c ≤ seamsEmitterLoose.ops c ∧ ppmFloor2 c ≤ ppmFloor6 c := by
  constructor <;> simp [LeafSeamTable.ops, seamsTight, seamsEmitterLoose, ppmFloor2, ppmFloor6]
  omega

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.tightening_shrinks_the_interval

/-- ANTI-VACUITY for the theorem above: the shrink is STRICT somewhere — at one Toffoli the
ceiling falls by 42 and the floor rises by 28, so neither inequality is an identity. -/
theorem tightening_is_strict_at_a_toffoli :
    seamsTight.ops { t := 7, toff := 1 } + 42 = seamsEmitterLoose.ops { t := 7, toff := 1 }
      ∧ ppmFloor2 { t := 7, toff := 1 } + 28 = ppmFloor6 { t := 7, toff := 1 } := by
  constructor <;> decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.tightening_is_strict_at_a_toffoli

/-- ⚠⚠ **THE SIDE CONDITION `perToff := 0` DEPENDS ON, EXHIBITED AS ITS OWN COUNTEREXAMPLE.**

`seamsTight` prices a `toff` at ZERO on the grounds that the `t` column already paid `6 · 7 = 42`
for it.  That reasoning needs the seven `t`s to BE THERE.  On the bare cost vector `{ toff := 1 }`
— one Toffoli charged with no `t` beside it — the tight table returns 0 merges for a leaf whose
emitted lowering is 42 PPMs, so it is not an upper bound.  The invariant that rescues it is
`7 * c.toff ≤ c.t`, which `Circ.costN?` maintains for every gate it prices (`xCtrlCost 2` emits the
two columns together) and which this lane's witness satisfies with 6 units of slack
(`7 · 3324 = 23268 ≤ 23274`, `#guard` under the COMPUTED header).  ⚠ A consumer that transports
`⟨6, 0, 8, 16, 1⟩` into `Model.SeamTable` without that hypothesis installs an UNSOUND ceiling. -/
theorem seamsTight_is_only_sound_under_the_toffoli_t_invariant :
    seamsTight.ops { toff := 1 } = 0
      ∧ ¬ (measOf (ccxToPPM wireA wireB wireT) ≤ seamsTight.ops { toff := 1 }) := by
  refine ⟨by decide, ?_⟩
  rw [ccx_ppm_tally.1]
  decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.seamsTight_is_only_sound_under_the_toffoli_t_invariant

/-! ## §4. `seamsTight` AND `ppmFloor6` ARE SOUND AT THE THIRTEEN LEAVES `50_Shor` CONTAINS
(AND AT THE DESIGN'S `ctrlH` LEAF)

⚠ "AT THESE LEAVES", NOT "AT EVERY LEAF".  Fourteen `Circ` terms are stated below — `CCX`, `X`,
`H`, `CX`, `measure`, `skip`, `Rz` at indices 0/1/2/3, `ctrl (Rz …)` at 0/1/2, and the
control-eliminated `CtrlGadget.ctrlH` (design §A.3; not a `50_Shor` leaf).  The emitter accepts
more than that (`prim`, `Rz` beyond index 3, `ctrl (Rz …)` beyond index 2) and this file proves
NOTHING about those.  ⚠⚠ And a leaf bracket is NOT a program bracket:
the ceiling composes only under a cross-leaf merge budget (W5-T20) and the FLOOR does not compose
at all (`ppmFloor6_fails_at_two_toffolis`).

The bracket, per leaf `g`: the emitter does not refuse `g`, `Circ.cost?` prices it, and the
emitted PPM count sits between `ppmFloor6` of that price and `seamsTight.ops` of it. -/

/-- One leaf's obligation: priced, lowered, and bracketed by the two tables. -/
def leafBracket (g : Circ) : Prop :=
  ∃ (c : Cost) (q : QParamPPMAST),
    Circ.cost? [] [] g = some c ∧ Circ.toQParamPPMAST g = some q
      ∧ ppmFloor6 c ≤ measOf q ∧ measOf q ≤ seamsTight.ops c

set_option maxHeartbeats 2000000 in
theorem leafBracket_CCX : leafBracket (.CCX wireA wireB wireT) := by
  refine ⟨{ t := 7, toff := 1 }, ccxToPPM wireA wireB wireT, rfl,
          ccx_is_the_emitters_output _ _ _, ?_, ?_⟩ <;>
    rw [ccx_ppm_tally.1] <;> decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.leafBracket_CCX

set_option maxHeartbeats 800000 in
theorem leafBracket_T : leafBracket (.Rz wireA (.lit 2)) := by
  refine ⟨{ t := 1 }, tToPPM wireA, rfl, t_is_the_emitters_output _, ?_, ?_⟩ <;>
    rw [t_ppm_tally.1] <;> decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.leafBracket_T

set_option maxHeartbeats 800000 in
theorem leafBracket_crz1 : leafBracket (.ctrl wireA (.Rz wireB (.lit 1))) := by
  refine ⟨{ t := 2, cliff := 2 }, crz1ToPPM wireA wireB, rfl,
          crz1_is_the_emitters_output _ _, ?_, ?_⟩ <;>
    rw [crz1_ppm_tally.1] <;> decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.leafBracket_crz1

set_option maxHeartbeats 4000000 in
/-- The control-eliminated `ctrlH` leaf, bracketed against ITS OWN price `{ t := 2, cliff := 15 }`
(`ppmFloor6 = 12 ≤ 36 ≤ 132`).  ⚠ Not `50_Shor`'s leaf — the artifact has no `H` under `ctrl` —
but the one design §A.3 lists, so it is stated on the same footing as the other three. -/
theorem leafBracket_ctrlH : leafBracket (CtrlGadget.ctrlH wireA wireB) := by
  refine ⟨{ t := 2, cliff := 15 }, ctrlHToPPM wireA wireB, rfl,
          ctrlH_is_the_emitters_output _ _, ?_, ?_⟩ <;>
    rw [ctrlH_ppm_tally.1] <;> decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.leafBracket_ctrlH

/-! ### §4a. The Clifford and synthesis leaves

These carry `t = 0`, so `ppmFloor6` is 0 on them and only the ceiling side has content.  Each is
still stated through the emitter, not asserted. -/

/-- The zero-`t` leaves the artifact contains, lowered and bracketed in one theorem: `X` (a frame
update, 0 PPMs), `H` and `CX` (3 π/4 rotations each, 6 PPMs), `Z`/`S` (`Rz` at index 0 and 1), the
`CZ` rung (`ctrl (Rz _ 0)`), `measure` (exactly 1), `skip`, and the two SYNTHESIS-STUB classes
`Rz _ 3` and `ctrl _ (Rz _ 2)`.

⚠ THE LAST THREE ARE HONEST BUT WEAK.  A stub emits 0 PPMs (`rz_leaf_tallies_by_index`), so its
ceiling holds *because the count is an under-count*, not because the table bounds a circuit.  They
are stated so the §4 coverage claim is checkable, not because they carry force. -/
def cliffordLeafBrackets : Prop :=
  leafBracket (.X wireA) ∧ leafBracket (.H wireA) ∧ leafBracket (.CX wireA wireB)
    ∧ leafBracket (.Rz wireA (.lit 0)) ∧ leafBracket (.Rz wireA (.lit 1))
    ∧ leafBracket (.ctrl wireA (.Rz wireB (.lit 0)))
    ∧ leafBracket (.measure wireA (.lit 0))
    ∧ leafBracket .skip
    ∧ leafBracket (.Rz wireA (.lit 3))
    ∧ leafBracket (.ctrl wireA (.Rz wireB (.lit 2)))

set_option maxHeartbeats 2000000 in
theorem clifford_leaves_bracketed : cliffordLeafBrackets := by
  refine ⟨⟨{ cliff := 1 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{ cliff := 1 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{ cliff := 1 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{ cliff := 1 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{ cliff := 1 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{ cliff := 3 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{ meas := 1 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{}, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{ rot := 1 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩,
          ⟨{ cliff := 2, rot := 2 }, _, rfl, eq_some_getD_of_isSome (d := .nop) ?_, ?_, ?_⟩⟩ <;>
    simp [Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.empty, PendingRun.emptyAt,
          PendingRun.push, PendingRun.flush, PendingRun.flushAt, QParamPPMAST.appS,
          Circ.runDistinct, gateRotsSym, xRotsSym, cxRotsSym, hRotsSym, rzRotSym, cpRungSym,
          RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
          RotMerge.findPartner, RotMerge.mergeableAt,
          PauliAlgebra.commutesDExact, PauliAlgebra.commutesD?, PauliAlgebra.factorAntiD?,
          PauliAlgebra.sameWireD?, PauliAlgebra.knownDistinct,
          rotsToPPMFrom, rotAncSlots, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
          measOf_rotToPPM_pauli, measOf_rotToPPM_quarter, measOf_rotToPPM_synth,
          ppmFloor6, LeafSeamTable.ops, seamsTight]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.clifford_leaves_bracketed

/-- ★★★★ **THE HEADLINE: BOTH TABLES ARE SOUND AT THE THIRTEEN LEAVES `50_Shor` CONTAINS, AND
AT THE DESIGN'S `ctrlH` LEAF.**

Fourteen leaves, each stated through `Circ.cost?` and `Circ.toQParamPPMAST` — the two functions the
rest of this lane's bracket is built from.  The `toff` column contributes NOTHING on the right and
the `t` column carries 6 on the left, which is exactly the tightening §G.2 prices at `52 → 5.6`.
⚠ The `rot` column is NOT among the verified ones — see `seamsTight`'s docstring.

⚠ THE SCOPE, EXACTLY.  "Thirteen leaves", not "every leaf" and not "the program".  Leaves outside
the list (`prim`, `Rz` beyond index 3, deeper `ctrl (Rz …)`) are unproved; the two stub leaves that
ARE listed hold only via an under-count; and NEITHER side of the bracket is known to compose — the
ceiling awaits W5-T20's cross-leaf merge budget, and the floor DEMONSTRABLY does not compose
(`ppmFloor6_fails_at_two_toffolis`, §5c).

⚠⚠ AND WHERE THE FORCE OF THIS THEOREM ACTUALLY COMES FROM — MEASURED, NOT ASSERTED.  An
adversarial sweep of fifteen FURTHER leaves (degenerate wires `CCX a a t` / `CCX a b b` / `CX a a`,
open exponents `Rz q (.var "k")` and `ctrl _ (Rz _ (.var "k"))`, `Z`, `CZ`, `Rz` at 4 and 5,
`ctrl (Rz …)` at 3 and 4) found `leafBracket` TRUE at every one of them — mostly because the
ceiling is loose there (`Rz 4`: meas 0, floor 0, ceiling 16) or because a synthesis stub scores 0.
So at LEAF granularity this predicate does not discriminate, and "sound at the thirteen leaves" is
a weaker statement than its ★★★★ suggests.  Its force comes from the TWO EXACT ROWS — `CCX` and
`T`, where `ppmFloor6 c = measOf q = seamsTight.ops c` with zero slack, which cannot be satisfied
by accident — and from the predicate FAILING one step up (`ppmFloor6_fails_at_two_toffolis`), not
from leaf coverage. -/
theorem seamsTight_sound_at_leaves :
    leafBracket (.CCX wireA wireB wireT) ∧ leafBracket (.Rz wireA (.lit 2))
      ∧ leafBracket (.ctrl wireA (.Rz wireB (.lit 1))) ∧ leafBracket (CtrlGadget.ctrlH wireA wireB)
      ∧ cliffordLeafBrackets :=
  ⟨leafBracket_CCX, leafBracket_T, leafBracket_crz1, leafBracket_ctrlH, clifford_leaves_bracketed⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.seamsTight_sound_at_leaves

/-- ANTI-VACUITY: `leafBracket` is REFUTABLE — lowering `perT` from 6 to 5 breaks the Toffoli leaf.
So the coefficient 6 is not slack that happens to hold; it is the smallest one that does. -/
theorem perT_cannot_be_five :
    ¬ (measOf (ccxToPPM wireA wireB wireT) ≤ (LeafSeamTable.mk 5 0 8 16 1).ops { t := 7, toff := 1 }) := by
  rw [ccx_ppm_tally.1]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.perT_cannot_be_five

/-- ANTI-VACUITY: and the FLOOR cannot be raised to 7 either — the Toffoli leaf is exactly 6 per
`t`.  Together with `perT_cannot_be_five` this pins the coefficient at 6 from both sides. -/
theorem ppmFloor_coefficient_cannot_be_seven :
    ¬ (7 * ({ t := 7, toff := 1 } : Cost).t ≤ measOf (ccxToPPM wireA wireB wireT)) := by
  rw [ccx_ppm_tally.1]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ppmFloor_coefficient_cannot_be_seven

/-! ## §5. FOUR HONESTY PINS

Each records a place where the tight table's justification has a boundary, so a later reader
cannot mistake §4 for more than it is.  The third (§5c) is the most important: it REFUTES the
raised floor one step above the leaf, over the emitter itself, and it is the reason `ppmFloor6`
may not be consumed by any composite statement.  The fourth (§5d) is the same failure re-measured
at program scale on transcribed numbers, kept only as corroboration. -/

set_option maxHeartbeats 2000000 in
/-- ⚠ **`seamsTight` IS SOUND FOR THE MERGED EMITTER, NOT FOR THE LEAF-LOCAL RULE.**  `gateToPPM`
— the rule that compiles a gate IN ISOLATION, without the straight-line run's Clifford merge —
emits **46** PPMs for the same Toffoli, which EXCEEDS `seamsTight.ops { t := 7, toff := 1 } = 42`.
The artifact is written by the merged emitter (`Circ.toQParamPPMAST`, via
`scripts/EmitQppmExamples.lean`), so §4 is the statement that matters; but any future consumer
that prices `gateToPPM` output must use 7 per `t`, not 6. -/
theorem ccx_leaf_local_rule_is_looser :
    measOf (gateToPPM (.CCX wireA wireB wireT)) = 46
      ∧ ¬ (measOf (gateToPPM (.CCX wireA wireB wireT)) ≤ seamsTight.ops { t := 7, toff := 1 }) := by
  have hleaf : measOf (gateToPPM (.CCX wireA wireB wireT)) = 46 := by
    simp [gateToPPM, rotsToPPMFrom, gateRotsSym, hRotsSym, cczRotsSym, rotAncSlots,
          closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
          measOf_rotToPPM_quarter, measOf_rotToPPM_inject]
  exact ⟨hleaf, by rw [hleaf]; decide⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ccx_leaf_local_rule_is_looser

/-- ⚠⚠ **THE MAGIC DEMAND `c.t + c.rot` UNDER-COUNTS THE COHERENT `CRz` RUNG BY ONE STATE.**
`Circ.cost?` prices `ctrl a (Rz b 1)` as `{ t := 2, cliff := 2 }` (the ABC identity, two
rotations); the emitter lowers it as `cpRungSym`'s THREE π/8 rotations and consumes three `|T⟩`.
A factory bound that reads `magicDemand` alone is therefore not an upper bound at this leaf.
Reported to the lane as a finding of W5-T19; the SEAM (time) side is unaffected. -/
theorem crz1_magic_exceeds_the_cost_column :
    magicOf (crz1ToPPM wireA wireB) = 3
      ∧ ¬ (magicOf (crz1ToPPM wireA wireB) ≤ ({ t := 2, cliff := 2 } : Cost).t
             + ({ t := 2, cliff := 2 } : Cost).rot) := by
  exact ⟨crz1_ppm_tally.2, by rw [crz1_ppm_tally.2]; decide⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.crz1_magic_exceeds_the_cost_column

/-! ### §5c. ⚠⚠⚠ THE THIRD PIN — `ppmFloor6` IS ALREADY FALSE AT **TWO** TOFFOLIS

The refutation of the raised floor does NOT need the program, and it does not need a single
transcribed number: it fires at the smallest composite the emitter can build.  Two `CCX` gates in
sequence are priced `{ t := 14, toff := 2 }`, so `ppmFloor6` demands 84 measurements — and the
emitter emits 80.  The missing 4 are one more `quarterRot` pair collapsed by
`RotMerge.mergeCliffords` ACROSS the seam between the two gates: the trailing `Z[t]` of the first
Toffoli's closing `H` and the leading `Z[t]` of the second Toffoli's opening `H` are separated only
by `Z`-type rotations, which commute, so they merge exactly as the intra-gate pair does (46 → 42).

⚠ THIS IS THE PIN THAT MATTERS, and it subsumes §5d.  A sum of per-leaf floors is not a floor for
their concatenation, and the deficit GROWS with the number of seams. -/

/-- Two Toffolis in sequence — the smallest composite on which `ppmFloor6` fails.  ⚠ Written with
the emitter's own `Circ.seq`; nothing about it is specific to this lane's program. -/
def twoCCX : Circ := .seq (.CCX wireA wireB wireT) (.CCX wireA wireB wireT)

/-- The emitter's lowering of that pair. -/
def twoCCXppm : QParamPPMAST := (Circ.toQParamPPMAST twoCCX).getD .nop

set_option maxHeartbeats 4000000 in
/-- ★★★★ **`ppmFloor6` IS NOT A FLOOR ABOVE ONE LEAF — PROVED ON THE EMITTER, NOTHING
TRANSCRIBED.**

Four conjuncts, and each carries its own weight:

  1. `Circ.cost? [] [] (CCX ⨾ CCX) = some { t := 14, toff := 2 }` — the price is the tree's own,
     not a chosen vector.
  2. `measOf twoCCXppm = 80` — the emitter's actual output, counted by the emitter's own counter.
     ⚠ 80 = 42 + 42 − 4: the cross-seam merge, measured.
  3. `¬ (ppmFloor6 { t := 14, toff := 2 } ≤ 80)` — 84 > 80.  **The raised floor is FALSE here.**
  4. `80 ≤ seamsTight.ops { t := 14, toff := 2 }` — the CEILING half still holds at the same
     point, so this theorem refutes exactly one of the two tightenings and not the other.

⚠⚠ CONSEQUENCE, BINDING ON EVERY DOWNSTREAM TASK.  `ppmFloor6` is a LEAF fact and may be cited
only leaf by leaf.  `Model.ppmFloor c = 2 * c.t + c.meas` must remain the whole-program LOWER
(time) bound; substituting `ppmFloor6` would make this lane's lower bound unsound against its own
emitter after just two gates.  `seamsTight` (the ceiling) is unaffected and remains T19's
deliverable, under the `7 * c.toff ≤ c.t` side condition of
`seamsTight_is_only_sound_under_the_toffoli_t_invariant`. -/
theorem ppmFloor6_fails_at_two_toffolis :
    Circ.cost? [] [] twoCCX = some { t := 14, toff := 2 }
      ∧ measOf twoCCXppm = 80
      ∧ ¬ (ppmFloor6 { t := 14, toff := 2 } ≤ measOf twoCCXppm)
      ∧ measOf twoCCXppm ≤ seamsTight.ops { t := 14, toff := 2 } := by
  have hmeas : measOf twoCCXppm = 80 := by
    simp [twoCCXppm, twoCCX, Circ.toQParamPPMAST, Circ.toPPMPending, PendingRun.empty,
          PendingRun.emptyAt, PendingRun.push, PendingRun.flush, PendingRun.flushAt,
          QParamPPMAST.appS, Circ.runDistinct, gateRotsSym, hRotsSym, cczRotsSym,
          RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
          RotMerge.findPartner, RotMerge.mergeableAt,
          PauliAlgebra.commutesDExact, PauliAlgebra.commutesD?, PauliAlgebra.factorAntiD?,
          PauliAlgebra.sameWireD?, PauliAlgebra.knownDistinct,
          rotsToPPMFrom, rotAncSlots, closedE, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, QParamPPMAST.seqAll,
          measOf_rotToPPM_pauli, measOf_rotToPPM_quarter, measOf_rotToPPM_inject]
  refine ⟨rfl, hmeas, ?_, ?_⟩
  · rw [hmeas]; decide
  · rw [hmeas]; decide

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ppmFloor6_fails_at_two_toffolis

/-- ANTI-VACUITY for the pin above, and it is the sharp one.

  * `0 < measOf twoCCXppm` together with `measOf .nop = 0` proves the emitter did NOT refuse the
    composite — had it refused, `twoCCXppm` would be the `.getD` default `.nop`, the count would
    be 0, and conjunct 3 of the pin would hold for the empty reason.  It is not.
  * `2 * 42 = 80 + 4` measures the deficit EXACTLY, and it is exactly the one `quarterRot` pair
    (4 PPMs) that the cross-seam merge removes.  So the refutation is not a rounding artefact:
    the mechanism named in the docstring is the arithmetic. -/
theorem two_toffolis_are_really_lowered :
    0 < measOf twoCCXppm
      ∧ measOf (.nop : QParamPPMAST) = 0
      ∧ 2 * measOf (ccxToPPM wireA wireB wireT) = measOf twoCCXppm + 4 := by
  refine ⟨?_, measOf_nop, ?_⟩
  · rw [ppmFloor6_fails_at_two_toffolis.2.1]; decide
  · rw [ppmFloor6_fails_at_two_toffolis.2.1, ccx_ppm_tally.1]

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.two_toffolis_are_really_lowered

/-! ### §5d. THE FOURTH PIN — THE SAME FAILURE RE-MEASURED AT PROGRAM SCALE

⚠ CORROBORATION ONLY.  §5c already refutes `ppmFloor6` above the leaf, over the emitter, with
nothing transcribed.  This pin re-measures the same failure at the lane's witness, where the
overshoot is 1728 rather than 4 — useful because it also shows the CEILING still covers the
artifact there.  It is kept for that second half.

This file may not import `Parse.lean` or `Bridge.lean` (it must build alone), so the two numbers
below are TRANSCRIBED, and their provenance is COMPUTED, not verified — ⚠ and NOTHING in this
module binds them to their sources, so an edit to the `.prog`, to the emitter or to `witnessPt`
leaves the two theorems below GREEN and describing a machine that no longer exists.  A consumer
that imports `Parse.lean` and `Bridge.lean` anyway (W5-T20) should add the two binding guards
`#guard witnessCostTranscribed = shCEfree.eval witnessPt.env []` and
`#guard artifactMeasTranscribed = Bridge.measC` in ITS file.  Because §5c needs no transcription,
these two are decorative, not load-bearing:

  * `witnessCostTranscribed` — `Parse.lean`'s own `#guard`: `shCEfree.eval (shorEnv 4 3 3 2 2 19) []
    == { t := 23274, toff := 3324, cliff := 142, rot := 6, meas := 4 }`.
  * `artifactMeasTranscribed` — `Bridge.lean`'s own `#guard measC = 137920`, the PPM count of the
    lowered `50_Shor.qppm` at the same point.

The ARITHMETIC on them is kernel-checked, and it refutes the lift. -/

/-- The control-free witness cost vector, transcribed from `Parse.lean`'s `#guard` (see §5c). -/
def witnessCostTranscribed : Cost :=
  { t := 23274, toff := 3324, cliff := 142, rot := 6, meas := 4 }

/-- The artifact's actually emitted PPM count at the witness, transcribed from `Bridge.lean`'s
`#guard measC = 137920` (see §5c). -/
def artifactMeasTranscribed : Nat := 137920

/-- ⚠⚠ **THE RAISED FLOOR OVERSHOOTS THE ARTIFACT BY 1728 — THE PROGRAM-SCALE ECHO OF §5c.**

`ppmFloor6` is sound at each of the thirteen leaves of §4, is already FALSE at two gates
(`ppmFloor6_fails_at_two_toffolis`, deficit 4), and by the witness the same cross-seam merging has
accumulated a deficit of 1728: `6 · 23274 + 4 = 139648 > 137920`.  A sum of floors is not a floor,
and the gap scales with the number of seams.

⚠ CONSEQUENCE, BINDING ON EVERY DOWNSTREAM TASK.  `Model.ppmFloor c = 2 * c.t + c.meas` must remain
the whole-program LOWER (time) bound.  Substituting `ppmFloor6` for it would make this lane's lower
bound UNSOUND against its own artifact.  A program-level raise needs a proved cross-leaf merge
BUDGET (how many π/4 the merge can remove), which is W5-T20 work and is not attempted here.

The companion inequality shows the incumbent floor is still true at the same point, so the fix is
not to abandon a floor — only to abandon THIS one above the leaf.

⚠ SUBJECT WARNING: unlike §5c, this theorem's subject is two TRANSCRIBED literals, so it is closed
arithmetic and `#print axioms` reports no axioms at all.  It corroborates; it does not refute.
§5c is the refutation. -/
theorem ppmFloor6_is_not_a_program_floor_on_transcribed_literals :
    ppmFloor6 witnessCostTranscribed = 139648
      ∧ ¬ (ppmFloor6 witnessCostTranscribed ≤ artifactMeasTranscribed)
      ∧ ppmFloor2 witnessCostTranscribed ≤ artifactMeasTranscribed := by
  refine ⟨by decide, by decide, by decide⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.ppmFloor6_is_not_a_program_floor_on_transcribed_literals

/-- The other half of the same picture, and the reason `seamsTight` is NOT withdrawn: the tight
CEILING still covers the artifact at the witness (140880 ≥ 137920, 2.1 % slack), and the witness
does satisfy the `perToff := 0` side condition `7 * c.toff ≤ c.t` — with 6 units to spare.  So the
tightening is half-usable: the CEILING side survives the lift arithmetic at this point, the FLOOR
side does not. -/
theorem seamsTight_ceiling_still_covers_the_artifact_at_the_witness_on_transcribed_literals :
    artifactMeasTranscribed ≤ seamsTight.ops witnessCostTranscribed
      ∧ 7 * witnessCostTranscribed.toff ≤ witnessCostTranscribed.t := by
  refine ⟨by decide, by decide⟩

#verify_clean FormalRV.Audit.Vanilla.SystemBounds.LeafPPM.seamsTight_ceiling_still_covers_the_artifact_at_the_witness_on_transcribed_literals

/-! ## COMPUTED, NOT VERIFIED

⚠ Everything below runs the COMPILER (`#eval` / `#guard`), not the kernel.  It is evidence that
the theorems above are about the numbers they claim to be about, and nothing more. -/

#guard measOf (ccxToPPM wireA wireB wireT) == 42
#guard magicOf (ccxToPPM wireA wireB wireT) == 7
#guard measOf (gateToPPM (.CCX wireA wireB wireT)) == 46
#guard measOf (tToPPM wireA) == 6
#guard measOf (crz1ToPPM wireA wireB) == 16
#guard magicOf (crz1ToPPM wireA wireB) == 3
#guard (Circ.toQParamPPMAST (.ctrl wireA (.H wireB))).isNone == true
-- ⚠ the RAW `ctrl (H)` above is refused; the ELIMINATED `CtrlGadget.ctrlH` is the design's 36
#guard (Circ.toQParamPPMAST (CtrlGadget.ctrlH wireA wireB)).isSome == true
#guard measOf (ctrlHToPPM wireA wireB) == 36
#guard magicOf (ctrlHToPPM wireA wireB) == 2
#guard Circ.cost? [] [] (CtrlGadget.ctrlH wireA wireB) == some { t := 2, cliff := 15 }
#guard Circ.cost? [] [] (.ctrl wireA (.H wireB)) == some { cliff := 2, rot := 4 }
#eval s!"ctrlH (eliminated): meas {measOf (ctrlHToPPM wireA wireB)}, magic \
{magicOf (ctrlHToPPM wireA wireB)}; bracket {ppmFloor6 { t := 2, cliff := 15 }} ≤ 36 ≤ \
{seamsTight.ops { t := 2, cliff := 15 }}; the RAW ctrl(H) price would allow \
{seamsTight.ops { cliff := 2, rot := 4 }}"
-- the 46 → 42 merge fires under the EMPTY distinctness witness, and on degenerate operands
#guard measOf (rotsToPPMFrom (.lit 0)
          (RotMerge.mergeCliffords [] (gateRotsSym (.CCX wireA wireB wireT)))).1 == 42
#guard measOf (ccxToPPM wireA wireA wireT) == 42
-- the four `Rz` index classes, in one line (the probe reported 2 and 6 for the last two)
#guard measOf (rotToPPM wireA (rzRotSym wireA (.lit 2))) == 6
#guard measOf (rotToPPM wireA (rzRotSym wireA (.lit 3))) == 0
#guard magicOf (rotToPPM wireA (rzRotSym wireA (.lit 3))) == 0
#eval (measOf (rotToPPM wireA (rzRotSym wireA (.lit 0))),
       measOf (rotToPPM wireA (rzRotSym wireA (.lit 1))),
       measOf (rotToPPM wireA (rzRotSym wireA (.lit 2))),
       measOf (rotToPPM wireA (rzRotSym wireA (.lit 3))))
-- the two coefficients, side by side, on the Toffoli leaf
#guard seamsTight.ops { t := 7, toff := 1 } == 42
#guard seamsEmitterLoose.ops { t := 7, toff := 1 } == 84
#guard ppmFloor2 { t := 7, toff := 1 } == 14
#guard ppmFloor6 { t := 7, toff := 1 } == 42
-- the ratio this task exists to move: (ceiling / floor) at one Toffoli, 6.0 → 1.0
#eval (seamsEmitterLoose.ops { t := 7, toff := 1 }, ppmFloor2 { t := 7, toff := 1 },
       seamsTight.ops { t := 7, toff := 1 }, ppmFloor6 { t := 7, toff := 1 })

-- ⚠ §5c NUMERICALLY: two Toffolis are 80, not 84 — the cross-seam merge, and the floor's death
#guard (Circ.toQParamPPMAST twoCCX).isSome == true
#guard measOf twoCCXppm == 80
#guard ppmFloor6 { t := 14, toff := 2 } == 84
#guard ¬ (ppmFloor6 { t := 14, toff := 2 } ≤ measOf twoCCXppm)
#guard measOf twoCCXppm ≤ seamsTight.ops { t := 14, toff := 2 }
#eval s!"one CCX = {measOf (ccxToPPM wireA wireB wireT)}, two = {measOf twoCCXppm} \
(sum of leaves would be {2 * measOf (ccxToPPM wireA wireB wireT)}); \
floor6 demands {ppmFloor6 { t := 14, toff := 2 }}, ceiling allows \
{seamsTight.ops { t := 14, toff := 2 }}"

/-! ### ⚠⚠ THE PROGRAM-SCALE REFUTATION, ON THE LANE'S OWN NUMBERS

`Parse.lean:302` (`#guard shCEfree.eval (shorEnv 4 3 3 2 2 19) [] == { t := 23274, toff := 3324,
cliff := 142, rot := 6, meas := 4 }`) and `Bridge.lean:250` (`#guard measC = 137920`).  Both are
COMPUTED facts in their own modules; the arithmetic on them is the kernel theorem
`ppmFloor6_is_not_a_program_floor_on_transcribed_literals`.  These guards are the numerical
restatement. -/
#guard ppmFloor6 { t := 23274, toff := 3324, cliff := 142, rot := 6, meas := 4 } == 139648
#guard ¬ (ppmFloor6 { t := 23274, toff := 3324, cliff := 142, rot := 6, meas := 4 } ≤ 137920)
-- and the incumbent floor is still true at that point, which is why it must stay
#guard ppmFloor2 { t := 23274, toff := 3324, cliff := 142, rot := 6, meas := 4 } ≤ 137920
-- the tight CEILING survives at the witness, with 2.1 % slack, and the `perToff := 0` side
-- condition `7 * toff ≤ t` holds there with only 6 units to spare
#guard seamsTight.ops { t := 23274, toff := 3324, cliff := 142, rot := 6, meas := 4 } == 140880
#guard 7 * 3324 ≤ 23274
#guard 23274 - 7 * 3324 == 6
#eval s!"ppmFloor6 @ witness = {ppmFloor6 witnessCostTranscribed} vs artifact \
{artifactMeasTranscribed} (≤ ? {decide (ppmFloor6 witnessCostTranscribed ≤ artifactMeasTranscribed)}); \
ppmFloor2 = {ppmFloor2 witnessCostTranscribed}; seamsTight ceiling = \
{seamsTight.ops witnessCostTranscribed}"

end FormalRV.Audit.Vanilla.SystemBounds.LeafPPM
