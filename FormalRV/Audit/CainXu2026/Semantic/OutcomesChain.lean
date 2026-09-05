import FormalRV.QParamSpec.Hoare.PreparedComposition
import FormalRV.Audit.TrivialCircuitFailsTheOutcomesColumn
import FormalRV.Audit.CainXu2026.ComposeFromGadgets
import FormalRV.Verifier.ProofGate

/-!
# Conditional outcome assembly and event-width regression checks

This module retains the parsed-call census, measurement/probability lemmas, and
event-width regression checks. The obsolete conditional outcome wrapper was removed;
the algorithmic distribution bound is still open.
The old event-width refutation has unsatisfiable hypotheses after the reader repair,
as checked by `cx_refutation_hypotheses_are_unsatisfiable`.

New gadget contracts and the canonical composition path are checked by `Audit.Hoare`.
Prepared-state and measurement helpers retained from the former `HoareChain` module now
live in `QParamSpec/Hoare/PreparedComposition.lean`; public state rules live in `Hoare.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.OutcomesChain

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Audit.CainXu2026.ProgramProof
  (cxProgC cxTopReq cxCosetPrepReq cxHadamardsReq cxExpMeasureReq)
open FormalRV.Audit.CainXu2026.ComposeFromGadgets (cxModExpReq)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability (evalF_one_eighth)
-- ⚠ `eventWidth` is NOT taken from `TrivialFails` any more: since 2026-09-04 it lives with
--   the definition it describes (`Meaning.eventWidth`, opened above), so the window and
--   `eventProb` cannot fall out of step.
open FormalRV.Audit.TrivialFails (eventProb_zeros_eq_zero)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability (bandFold_zero bandRead_zero_regs)
open Matrix

/-! ## §1  THE BLOCKS THIS ROW STANDS ON, BOUND TO THE ARTIFACT

★ `cxIQFT` had **no** Lean binding anywhere in the tree before this line, which is why it could not
appear as a hypothesis of anything.  The other five are read from `ProgramProof.lean` /
`ComposeFromGadgets.lean` rather than re-bound — a second `qparmspec_def` for the same unit would be
a second constant for one block. -/

qparmspec_def cxIQFTReq from
  "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cxIQFT"

/-- ★ the new binding names the unit it claims. -/
theorem cxIQFTReq_names_its_unit : cxIQFTReq.unit = "cxIQFT" := rfl

/-- ★ …and it is a full triple, so it is a row and not a placeholder. -/
theorem cxIQFTReq_is_a_full_triple :
    (cxIQFTReq.assumes.isSome && cxIQFTReq.ensures.isSome) = true := rfl

/-! ## §2  ★★★★★ THE REACHABLE SET, PINNED TO THE PROGRAM BODY

⚠ "Every reachable gadget" is a claim about the ARTIFACT, so it is stated as a `rfl` against the
parse rather than asserted in a comment.  `program cainxu2026`'s body is eight statements: six
calls, one `X`, and one `for` of `measure`s.  Rename or reorder any of them and this line stops
compiling — which is the only way the hypothesis list of §6 can be kept honest. -/

/-- ★★★★★ **THE SIX GADGETS `program cainxu2026` CALLS, IN ORDER, OFF THE PARSE.** -/
theorem cxProg_calls_exactly_these_six_gadgets :
    ∃ (a1 a2 a3 a4 a5 a6 : List GExpr) (m1 m2 m3 m4 m5 m6 : MapExpr)
      (w : GExpr) (bi : String) (lo hi : GExpr) (body : Circ),
      cxProgC
        = Circ.seq (Circ.call "cosetPrepFromZero" a1 m1)
            (Circ.seq (Circ.call "cosetPrepFromZero" a2 m2)
              (Circ.seq (Circ.call "hadamards" a3 m3)
                (Circ.seq (Circ.X w)
                  (Circ.seq (Circ.call "cxModExp" a4 m4)
                    (Circ.seq (Circ.call "cxIQFT" a5 m5)
                      (Circ.seq (Circ.call "cxExpMeasure" a6 m6)
                        (Circ.forRange bi lo hi body))))))) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-! ## §3-§4  ★ THE `≥`-SHAPE RULES NOW LIVE ON THE SHARED RAIL

`eventReads`, `specOutcomes_prPred_of_goodMass` and `specOutcomesOf_nil_of_goodMass` were written
here first, but nothing in them mentions Cain-Xu: they are general in `b : SpecBlock`.  They have
MOVED to `FormalRV/QParamSpec/OutcomesBornBound.lean`, beside the dual `≤` bound
(`specOutcomesOf_born_bound_nil`) that this file already cites, so that Gidney2025 and GE2021 reach
the SAME rule instead of each grown a copy.  ⚠ One definition site: `grep -c` them.

They are still in scope here unqualified — same namespace, opened below. -/


/-! ## §5  ★★★★★★ THE CITATION — `cxExpMeasure`'s PARSED ROW, DECODED

The one gadget row the top `outcomes` column can actually consume.  `spec cxExpMeasure` opens
`∀ e < 2^(numMults*wExp)` and its `outcomes` line is `Pr[ c[cb, cb + numMults*wExp) = e ] = 1`, so
at each `e` the row says: the record band reads exactly `e`.  Nothing here re-derives that — it is
read out of `specOutcomesOf`. -/

/-- ★ the parse shape of `cxExpMeasure`'s binder and `outcomes` line, off the artifact. -/
theorem cxExpMeasure_parse_shape :
    ∃ (bd : SExpr) (BAND : Band),
      cxExpMeasureReq.binders = [("e", some bd)]
      ∧ cxExpMeasureReq.outcomes = Outcomes.prCmp BAND (SExpr.var "e") CmpOp.eq (SExpr.lit 1) :=
  ⟨_, _, rfl, rfl⟩

/-- ★★★★★★ **THE CALLEE'S ROW, AS A NUMBER.**  From `specOutcomesOf cxExpMeasureReq` — the PARSED
row — the record band's Born read at the binder's own value is `1`.

⚠ This is the ONLY point at which a gadget's `spec { … }` text enters the top row's proof, and it
enters through its `outcomes` column, not through a Lean restatement of it. -/
theorem cxExpMeasure_reads_its_binder (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (Cmeas : BaseCom dim) (bd : SExpr) (BAND : Band) (pre : Assertion)
    (hbind : cxExpMeasureReq.binders = [("e", some bd)])
    (hass : cxExpMeasureReq.assumes = some pre)
    (hout : cxExpMeasureReq.outcomes = Outcomes.prCmp BAND (SExpr.var "e") CmpOp.eq (SExpr.lit 1))
    (hg : ∀ j : Nat, j < toN (SExpr.evalF de F c bd) →
        SProp'.holds de F (c.withVar "e" ((j : Nat) : ℂ)) cxExpMeasureReq.requires.guard)
    (hrow : specOutcomesOf cxExpMeasureReq de F c dim Cmeas) :
    ∀ e : Nat, e < toN (SExpr.evalF de F c bd) →
      (bandReadsProb dim (BAND.wires de F (c.withVar "e" ((e : Nat) : ℂ))) e
        (rowOutputState de F (c.withVar "e" ((e : Nat) : ℂ)) Cmeas pre)).re = 1 := by
  intro e he
  have h0 : underBinders de F cxExpMeasureReq.binders c
      (fun c' => SProp'.holds de F c' cxExpMeasureReq.requires.guard →
        match cxExpMeasureReq.assumes with
        | some p =>
            specOutcomes cxExpMeasureReq de F c' dim
              (c_eval Cmeas (Assertion.toVec de F c' dim p
                * (Assertion.toVec de F c' dim p)ᴴ))
        | none => cxExpMeasureReq.outcomes = Outcomes.none) := hrow
  rw [hbind] at h0
  have h2 := h0 e he (hg e he)
  rw [hass] at h2
  have h4 : outcomesHolds de F (c.withVar "e" ((e : Nat) : ℂ)) dim
      (rowOutputState de F (c.withVar "e" ((e : Nat) : ℂ)) Cmeas pre)
      cxExpMeasureReq.outcomes := h2
  rw [hout] at h4
  have hval : toN (SExpr.evalF de F (c.withVar "e" ((e : Nat) : ℂ)) (SExpr.var "e")) = e := by
    have hv0 : SExpr.evalF de F (c.withVar "e" ((e : Nat) : ℂ)) (SExpr.var "e")
        = (c.withVar "e" ((e : Nat) : ℂ)).lookupVar "e" := by
      conv_lhs => rw [SExpr.evalF]
    rw [hv0, lookupVar_withVar_shadows]
    exact toN_natCast e
  have h5 : CmpOp.relR CmpOp.eq
      (bandReadsProb dim (BAND.wires de F (c.withVar "e" ((e : Nat) : ℂ)))
        (toN (SExpr.evalF de F (c.withVar "e" ((e : Nat) : ℂ)) (SExpr.var "e")))
        (rowOutputState de F (c.withVar "e" ((e : Nat) : ℂ)) Cmeas pre)).re
      (SExpr.evalF de F (c.withVar "e" ((e : Nat) : ℂ)) (SExpr.lit 1)).re := h4
  rw [hval] at h5
  have h6 : (SExpr.evalF de F (c.withVar "e" ((e : Nat) : ℂ)) (SExpr.lit 1)).re = 1 := by
    have h6' : SExpr.evalF de F (c.withVar "e" ((e : Nat) : ℂ)) (SExpr.lit 1) = ((1 : ℕ) : ℂ) := by
      conv_lhs => rw [SExpr.evalF]
    rw [h6']
    norm_num
  rw [h6] at h5
  exact h5

/-! The former conditional outcome wrapper was removed: its five prepared-row
hypotheses were unused and its probability-transfer equation was assumed for an arbitrary
command. Actual source-stage composition and coherent measurement transfer now live in
`HoareProgram.lean` and the shared Hoare measurement modules. The analytic prefix bound
remains an independent proof obligation. -/

/-! ## §7  ⚠⚠⚠ THE CONTROL — AND IT REFUTES THE ROW

The standing rule of this tree is that a hypothesis set must be shown SATISFIABLE before a theorem
that consumes it counts as progress (`an-exists-witness-does-not-discharge-a-forall-hypothesis`).
Put to §6's `hgood`, the answer is NO at the artifact's own offsets — and the reason is a defect in
`eventProb`, not in the chain.

★★ NO DUPLICATE RULES — AND ONE THING THE READER MUST BE TOLD.  §7's two generic lemmas GENERALISE
shipped ones and are PINNED as such (`bandRead_zero_regs_is_the_zero_instance`,
`eventProb_zeros_needs_more_than_this`), so neither is a sibling proof path.

⚠⚠ THEY ARE ALSO STATED, INDEPENDENTLY AND THE SAME DAY, IN
`FormalRV/Audit/Gidney2025/Semantic/OutcomesChain.lean` §2 (`bandRead_zero_above`,
`testBit_false_above`, `eventProb_of_rejecting_predicate`) — a parallel session found the SAME
defect in `70_Gidney2025.prog`.  **That module is not importable**: it is registered in no
aggregator, so it has no olean and `lake env lean` on anything importing it fails outright.  When
one of the two is registered the pair MUST be merged into a single home (the natural one is
`Audit/TrivialCircuitFailsTheOutcomesColumn.lean`, which both already import); until then the
duplication is a fact of the build, recorded here rather than hidden. -/

/-- the low end of both words `spec cainxu2026`'s `outcomes` line reads, as the artifact writes it.
    ⚠ an `.app`, not a `.var` — which is why §7's offset hypothesis is stated at the reading ctx:
    `evalF_var_regs_blind` covers a `.var` base and there is no `.app` twin of it in the tree. -/
def cxOffsetE : SExpr :=
  SExpr.app "measLaChain"
    [SExpr.var "wExp", SExpr.var "wMul", SExpr.var "W",
     SExpr.var "numMults", SExpr.var "numWinMul"]

/-- ★ the shape of Cain–Xu's predicate: an `ehGoodPair` conjunct AND the 2026-08-29 `≠ 0`
conjunct on a `c`-band read whose low end is `cxOffsetE`.  `rfl` against the parse.

⚠ 2026-09-04: the SPACE and the HIGH END are now written out rather than existentially bound —
`c[measLaChain(…), measLaChain(…) + nA)` — because §7d needs both: the space, to know that
`SProp'.cBands` collects this band; the high end, to know the band is NONEMPTY.  Still `rfl`, so
both are read off the artifact and not chosen here. -/
theorem cx_pred_second_conjunct_is_an_offset_band :
    ∃ (l : SProp') (st : SExpr) (bnd : SExpr),
      cxTopReq.outcomes = Outcomes.prPred
        (SProp'.and l (SProp'.cmp CmpOp.ne
          (SExpr.bandRead Space.c cxOffsetE (cxOffsetE.add (SExpr.var "nA")) st) (SExpr.lit 0)))
        CmpOp.ge bnd :=
  ⟨_, _, _, rfl⟩

/-- ★ the block's `requires` is a CONJUNCTION, not an implication, so `specOutcomesOf`'s guard is
`tt` and the `outcomes` column is claimed UNCONDITIONALLY.  `rfl` against the parse. -/
theorem cx_guard_is_tt : cxTopReq.requires.guard = SProp'.tt := rfl

/-! ### §7z  THE TWO GENERIC LEMMAS, EACH A PINNED GENERALISATION OF A SHIPPED ONE -/

/-- ★★ **A `c`-BAND BASED AT OR ABOVE `B` READS `0` WHEN THE REGISTER IS CLEAR FROM `B` UP.**

Generalises `ShorSucceedsWithBoundedProbability.bandRead_zero_regs`, which is the `B = 0` corner
(there the WHOLE register must be clear).  The generalisation is what the offset defect needs: the
summation variable `v` of `eventProb` is only `w` bits wide, so the register is clear from `w` up
and from nowhere below.

⚠ `SExpr.bandRead` reads `c.regs (lo + st*j)` — the base `lo` is used RAW, with no `recBase` shift,
while `Band.wires` (QParamAst.lean:77) DOES shift a `.c` band by `recBase`.  The two readings of one
band therefore disagree by `recBase`, and `eventProb` uses the first for the predicate and the
second for the Born read. -/
theorem bandRead_zero_from (de : DefEnv) (F : Nat) (c : Ctx) (B : Nat)
    (hz : ∀ w, B ≤ w → c.regs w = false) (sp : Space) (lo hi st : SExpr)
    (hlo : B ≤ toN (SExpr.evalF de F c lo)) :
    SExpr.evalF de F c (SExpr.bandRead sp lo hi st) = ((0 : Nat) : ℂ) := by
  conv_lhs => rw [SExpr.evalF]
  show (if toN (SExpr.evalF de F c st) == 0 then 0 else
      ((((List.range ((toN (SExpr.evalF de F c hi) - toN (SExpr.evalF de F c lo)
              + toN (SExpr.evalF de F c st) - 1) / toN (SExpr.evalF de F c st))).foldl
        (fun acc j => acc + (if c.regs (toN (SExpr.evalF de F c lo)
            + toN (SExpr.evalF de F c st) * j) then 2 ^ j else 0)) 0 : Nat) : ℂ))) = _
  split
  · simp
  · have hfold : ∀ (L : List Nat) (n : Nat), n = 0 →
        L.foldl (fun acc j => acc + (if c.regs (toN (SExpr.evalF de F c lo)
            + toN (SExpr.evalF de F c st) * j) then 2 ^ j else 0)) n = 0 := by
      intro L
      induction L with
      | nil => intro n hn; exact hn
      | cons a t ih =>
          intro n hn
          refine ih _ ?_
          rw [hn]
          show (0 : Nat) + (if c.regs (toN (SExpr.evalF de F c lo)
              + toN (SExpr.evalF de F c st) * a) then 2 ^ a else 0) = 0
          rw [hz _ (Nat.le_trans hlo (Nat.le_add_right _ _))]
          simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    rw [hfold _ 0 rfl]

/-- the `B = 0` instance of the above, written out so it can be PINNED against the shipped one. -/
theorem bandRead_zero_from_at_zero (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hregs : ∀ w, c.regs w = false) (sp : Space) (lo hi st : SExpr) :
    SExpr.evalF de fuel c (SExpr.bandRead sp lo hi st) = ((0 : Nat) : ℂ) :=
  bandRead_zero_from de fuel c 0 (fun w _ => hregs w) sp lo hi st (Nat.zero_le _)

/-- ★★ **THE PIN — the shipped `bandRead_zero_regs` and the `B = 0` instance of `bandRead_zero_from`
are the SAME PROPOSITION.**  The equation elaborates only if they are, which is what makes
`bandRead_zero_from` a widening of a shipped lemma rather than a sibling proof path for it. -/
theorem bandRead_zero_regs_is_the_zero_instance :
    @bandRead_zero_regs = @bandRead_zero_from_at_zero := rfl

/-- ★★ **THE SUMMATION VARIABLE HAS NO BITS AT OR ABOVE THE WINDOW.**  This is the whole of the
defect: `eventProb` ranges `v` over `[0, 2^W)`, so `v` is silent on every slot index `≥ W`. -/
theorem testBit_false_from (v W B : Nat) (hv : v < 2 ^ W) (hWB : W ≤ B) :
    ∀ w, B ≤ w → Nat.testBit v w = false :=
  fun w hw => Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (Nat.le_trans hWB hw)))

open Classical in
/-- ★★★★★ **AN EVENT NO READING SATISFIES HAS PROBABILITY `0`** — for EVERY state, so this says
nothing about any circuit.

⚠ NOT a restatement of `TrivialFails.eventProb_zeros_eq_zero`: that one fixes the state to the
all-`|0⟩` one, carries a wire bound, and rejects only the reading `v = 0`.  Here the state is
arbitrary and no term of the sum is ever reached, so neither implies the other — the pin below
records exactly that. -/
theorem eventProb_eq_zero_of_no_witness (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (rho : DensityMat dim) (pr : SProp')
    (hno : ∀ v : Nat, v < 2 ^ (eventWidth de F c pr) →
      ¬ SProp'.holds de F { c with regs := fun k => Nat.testBit v k } pr) :
    eventProb de F c dim rho pr = 0 :=
  -- ⚠ 2026-09-04: NO SECOND PROOF.  The body used to be a `show` + `List.sum_eq_zero` here and
  --   ANOTHER copy of the same argument in `Gidney2025/Semantic/OutcomesChain.lean`.  Both now
  --   cite the one lemma, which lives with `eventProb` itself.  This declaration survives only as
  --   the instance at the window `eventProb` actually uses.
  Meaning.eventProbAtWidth_eq_zero_of_no_witness de F c dim rho pr (eventWidth de F c pr) hno

/-- ⚠ **PIN — the shipped `eventProb_zeros_eq_zero` is NOT an instance, and this says why.**  Its
`hfail` rejects the ONE reading `v = 0`; the lemma above needs every `v < 2^w` rejected.  At width
`0` the two coincide, and that is the only place they do — written out so nobody deletes one for
the other. -/
theorem eventProb_zeros_needs_more_than_this (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (rho : DensityMat dim) (pr : SProp') (hw : eventWidth de F c pr = 0)
    (hfail : ¬ SProp'.holds de F { c with regs := fun _ => false } pr) :
    eventProb de F c dim rho pr = 0 := by
  refine eventProb_eq_zero_of_no_witness de F c dim rho pr ?_
  intro v hv
  rw [hw] at hv
  have hv0 : v = 0 := by simpa using hv
  subst hv0
  simpa using hfail

/-! ### §7a  THE PREDICATE REJECTS EVERY READING THE BORN SUM RANGES OVER -/

/-- ★★★★★ **CAIN–XU's EVENT PREDICATE IS FALSE AT EVERY `v` THE SUM VISITS**, once the band base
sits at or above the window width.  The `≠ 0` conjunct is what fails: the band reads `0`. -/
theorem cx_pred_rejects_every_reading (de : DefEnv) (F : Nat) (c : Ctx)
    (l : SProp') (sp : Space) (hi st : SExpr) (pr : SProp') (offv : Nat)
    (hpr : pr = SProp'.and l (SProp'.cmp CmpOp.ne
        (SExpr.bandRead sp cxOffsetE hi st) (SExpr.lit 0)))
    (hwin : eventWidth de F c pr ≤ offv)
    (hoff : ∀ v : Nat,
        offv ≤ toN (SExpr.evalF de F { c with regs := fun k => Nat.testBit v k } cxOffsetE)) :
    ∀ v : Nat, v < 2 ^ eventWidth de F c pr →
      ¬ SProp'.holds de F { c with regs := fun k => Nat.testBit v k } pr := by
  intro v hv hholds
  rw [hpr] at hholds
  have h2 : CmpOp.rel CmpOp.ne
      (toI (SExpr.evalF de F { c with regs := fun k => Nat.testBit v k }
        (SExpr.bandRead sp cxOffsetE hi st)))
      (toI (SExpr.evalF de F { c with regs := fun k => Nat.testBit v k }
        (SExpr.lit 0))) := hholds.2
  rw [bandRead_zero_from de F { c with regs := fun k => Nat.testBit v k } offv
      (fun w hw => testBit_false_from v (eventWidth de F c pr) offv hv hwin w hw)
      sp cxOffsetE hi st (hoff v)] at h2
  have hz0 : SExpr.evalF de F { c with regs := fun k => Nat.testBit v k } (SExpr.lit 0)
      = ((0 : ℕ) : ℂ) := by conv_lhs => rw [SExpr.evalF]
  rw [hz0] at h2
  exact h2 rfl

/-! ### §7b  THE ROW, REFUTED — FOR EVERY LOWERING -/

/-- ⚠⚠⚠★★★★★★★★ **THE TOP `outcomes` ROW OF `80_CainXu2026.prog` IS FALSE WHENEVER THE PREDICATE'S
RECORD OFFSET REACHES THE EVENT WIDTH.**

`hwin`/`hoff` are the offset condition: `measLaChain(wExp, wMul, W, numMults, numWinMul)` — the low
end of BOTH words the predicate reads — is at least `eventWidth`, the number of bits `eventProb`
actually enumerates.  Under `spec cainxu2026`'s own `requires` (`0 < numMults`, `0 < numWinMul`,
`0 < W`, `0 < wExp`) that measurement count dwarfs the width `max(nA, numMults·wExp − nA)`, so the
condition holds at every intended parameter point; and it is FREE wherever the width is `0`, since
`0 ≤ n` always.

⚠ THE CONCLUSION QUANTIFIES OVER `C`, AND NO GADGET APPEARS.  No circuit whatsoever satisfies the
row there — so this is not a statement about the program being wrong, it is a statement about the
READING.  Same defect, same day, as `Gidney2025.OutcomesChain.g25_top_outcomes_is_refuted`. -/
theorem cx_outcomes_row_is_false_when_the_offset_reaches_the_event_width
    (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (l : SProp') (sp : Space) (hi st : SExpr) (pr : SProp') (pre : Assertion) (offv : Nat)
    (hpr : pr = SProp'.and l (SProp'.cmp CmpOp.ne
        (SExpr.bandRead sp cxOffsetE hi st) (SExpr.lit 0)))
    (hass : cxTopReq.assumes = some pre)
    (hout : cxTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)))
    (hwin : eventWidth de F c pr ≤ offv)
    (hoff : ∀ v : Nat,
        offv ≤ toN (SExpr.evalF de F { c with regs := fun k => Nat.testBit v k } cxOffsetE)) :
    ¬ specOutcomesOf cxTopReq de F c dim C := by
  intro hrow
  -- the row, unfolded to the Born inequality (`requires` is a conjunction, so the guard is `tt`)
  have hb := specOutcomesOf_born_bound_nil cxTopReq de F c dim C pre pr _ rfl hass hout
    (by rw [cx_guard_is_tt]; trivial) hrow
  rw [evalF_one_eighth] at hb
  rw [eventProb_eq_zero_of_no_witness de F c dim (rowOutputState de F c C pre) pr
      (cx_pred_rejects_every_reading de F c l sp hi st pr offv hpr hwin hoff)] at hb
  norm_num at hb

/-! ### §7b-fix  ★★★★★★★★ **AND WITH THE 2026-09-04 REPAIR THE REFUTATION CANNOT FIRE.**

`Meaning.eventWidth` was the maximum band WIDTH (`hi - lo`) and is now the maximum band EXTENT
(`hi`).  The refutation above needs `eventWidth ≤ offv ≤ (the band's own base)` — i.e. the window
must STOP BELOW the base of a band the predicate itself names.  Under the extent reading that is
impossible for a NONEMPTY band: the window reaches the band's TOP, which is strictly above its
base.  §7d proves exactly that, so §7a/§7b are now vacuously true and the row is no longer refuted
by anything in this file.

⚠ THIS IS NOT "the refutation was wrong".  It was a correct measurement of the READER, and it is
what forced the reader to be repaired; the two theorems are kept, with their hypotheses now shown
unsatisfiable, so that the measurement and its resolution stay in one place. -/

/-- ★ every context an `outcomes` row is read at has a CLEAR register — `blockCtx` never sets
`regs`, so it keeps `Ctx`'s default.  `rfl`, and it is what lets §7d instantiate the offset
hypothesis at the un-overridden context. -/
theorem blockCtx_regs_are_clear (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (env : VarEnv) :
    (blockCtx b de fuel dim env).regs = fun _ => false := rfl

/-- ★★ **THE BAND THE `≠ 0` CONJUNCT NAMES IS NONEMPTY** — its width is `nA`, and `0 < nA` is the
FIRST LINE of `spec cainxu2026`'s own `requires` column. -/
theorem cx_offset_band_is_nonempty (de : DefEnv) (F : Nat) (c : Ctx) (o n : Nat)
    (hoffv : SExpr.evalF de F c cxOffsetE = ((o : Nat) : ℂ))
    (hnA : SExpr.evalF de F c (SExpr.var "nA") = ((n : Nat) : ℂ)) (hn : 0 < n) :
    toN (SExpr.evalF de F c cxOffsetE)
      < toN (SExpr.evalF de F c (cxOffsetE.add (SExpr.var "nA"))) := by
  have hadd : SExpr.evalF de F c (cxOffsetE.add (SExpr.var "nA")) = (((o + n : Nat)) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hoffv, hnA]; push_cast; ring
  rw [hoffv, hadd]
  simp only [toN, toI_natCast, Int.toNat_natCast]
  omega

/-- ⚠⚠⚠★★★★★★★★ **§7a/§7b's HYPOTHESES ARE UNSATISFIABLE AFTER THE REPAIR.**

`hwin` (`eventWidth ≤ offv`) and `hoff` (`offv ≤ measLaChain(…)`) together say the sampled window
stops at or below the base of the band the predicate reads.  With the window measured by EXTENT
that is a contradiction as soon as the band is nonempty — which `0 < nA`, a clause of the block's
own `requires`, gives.  So `cx_outcomes_row_is_false_when_the_offset_reaches_the_event_width` can
never be applied again, at any context whose register is clear (every `blockCtx`).

★ NOTHING ABOUT THE ARTIFACT CHANGED.  The `.prog` names the same two words at the same offsets;
the reader now looks where they are. -/
theorem cx_refutation_hypotheses_are_unsatisfiable
    (de : DefEnv) (F : Nat) (c : Ctx) (l : SProp') (st : SExpr) (pr : SProp') (offv o n : Nat)
    (hpr : pr = SProp'.and l (SProp'.cmp CmpOp.ne
        (SExpr.bandRead Space.c cxOffsetE (cxOffsetE.add (SExpr.var "nA")) st) (SExpr.lit 0)))
    -- the register is clear at the context the row is read at (`blockCtx_regs_are_clear`)
    (hregs : c.regs = fun _ => false)
    -- the block's own `requires`: `0 < nA`, at the parameter point's readings
    (hoffv : SExpr.evalF de F c cxOffsetE = ((o : Nat) : ℂ))
    (hnA : SExpr.evalF de F c (SExpr.var "nA") = ((n : Nat) : ℂ)) (hn : 0 < n)
    -- …and §7b's two hypotheses, verbatim
    (hwin : eventWidth de F c pr ≤ offv)
    (hoff : ∀ v : Nat,
        offv ≤ toN (SExpr.evalF de F { c with regs := fun k => Nat.testBit v k } cxOffsetE)) :
    False := by
  -- (1) at `v = 0` the register override IS the context, so `hoff` speaks about `c` itself.
  have hc : ({ c with regs := fun k => Nat.testBit 0 k } : Ctx) = c := by
    have hfun : (fun k => Nat.testBit 0 k) = c.regs := by
      rw [hregs]; funext k; simp
    rw [hfun]
  have hoff0 : offv ≤ toN (SExpr.evalF de F c cxOffsetE) := by
    have h := hoff 0; rwa [hc] at h
  -- (2) the band is one of the predicate's own `c`-bands …
  have hmem : (cxOffsetE, cxOffsetE.add (SExpr.var "nA")) ∈ pr.cBands := by
    rw [hpr]
    simp [SProp'.cBands, SExpr.cBands]
  -- (3) … and it is nonempty, so the window reaches strictly past its base.
  have hcov : toN (SExpr.evalF de F c cxOffsetE) < eventWidth de F c pr :=
    Meaning.eventWidth_covers_every_slot_a_nonempty_band_names de F c pr
      (cxOffsetE, cxOffsetE.add (SExpr.var "nA")) hmem
      (cx_offset_band_is_nonempty de F c o n hoffv hnA hn)
  omega


/-! ### §7c  ⚠⚠ WHAT THAT SAID ABOUT §6 — ITS GOOD SET WAS EMPTY

⚠ SUPERSEDED BY §7e.  This theorem carries §7b's `hwin`/`hoff` pair verbatim, and
`cx_refutation_hypotheses_are_unsatisfiable` proves that pair contradictory under the repaired
`eventWidth`.  It is kept, unweakened, as the record of what the old reader forced. -/

/-- ⚠⚠⚠★★★★★★ **§6's `hgood` FORCES `S = ∅` AT THE ARTIFACT'S OWN OFFSETS.**

So the former conditional wrapper's mass premise read `1/8 ≤ ∑_{e ∈ ∅} p e = 0` — false — and the
chain, however many gadget rows it is handed, cannot fire.  ★ This is the anti-vacuity line for
§6, stated about §6's OWN hypothesis and not about the conclusion: the obstruction is upstream of
every gadget, in how `eventProb` addresses the record. -/
theorem cx_good_set_is_empty_at_the_artifact_offsets
    (de : DefEnv) (F : Nat) (c : Ctx)
    (l : SProp') (sp : Space) (hi st : SExpr) (pr : SProp') (offv : Nat) (S : Finset Nat)
    (hpr : pr = SProp'.and l (SProp'.cmp CmpOp.ne
        (SExpr.bandRead sp cxOffsetE hi st) (SExpr.lit 0)))
    (hwin : eventWidth de F c pr ≤ offv)
    (hoff : ∀ v : Nat,
        offv ≤ toN (SExpr.evalF de F { c with regs := fun k => Nat.testBit v k } cxOffsetE))
    (hSsub : S ⊆ Finset.range (2 ^ eventWidth de F c pr))
    (hgood : ∀ e ∈ S, SProp'.holds de F { c with regs := fun k => Nat.testBit e k } pr) :
    S = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact cx_pred_rejects_every_reading de F c l sp hi st pr offv hpr hwin hoff e
    (Finset.mem_range.mp (hSsub he)) (hgood e he)

/-- ★ …and therefore the mass hypothesis is `1/8 ≤ 0`.  Written out so the failure is a NUMBER,
not an inference the reader is asked to make. -/
theorem cx_chain_mass_hypothesis_is_one_eighth_le_zero (p : Nat → ℝ) :
    ¬ ((1 : ℝ) / 8 ≤ ∑ e ∈ (∅ : Finset Nat), p e) := by
  simp


/-! ### §7e  ★★★★★★★★ THE ANTI-VACUITY LINE — §6's `hgood` IS SATISFIABLE AFTER THE REPAIR

§7b-fix kills the refutation, and §7c dies with it.  Neither says the Born sum ever ACCEPTS a
reading — and a reader under which every event still had probability `0` would leave the `≥ 1/8`
row exactly as unprovable as before.  ⚠ SO THE REPAIR IS ONLY WORTH THE NAME IF A GOOD READING
EXISTS.  This section exhibits one: the reading that sets the band's own base bit, `2 ^ measLaChain(…)`.

★ IT IS PRECISELY THE READING THE OLD WINDOW COULD NOT HOLD.  Under `hi - lo` the window stopped at
or below `lo`, so `2 ^ lo` was out of range by construction; under the extent it is in range because
the window reaches the band's top.  The witness and the refutation are the same fact with opposite
signs. -/

/-- ★★★★★★ **A READING IN THE WINDOW SATISFIES CAIN–XU's `≠ 0` CONJUNCT.**

The band is `c[measLaChain(…), measLaChain(…) + nA)` — read off the artifact by
`cx_pred_second_conjunct_is_an_offset_band` — and `0 < nA` is the FIRST LINE of `spec cainxu2026`'s
own `requires`, the same clause §7b-fix uses.

⚠ The offset is an `.app`, so as in §7 its reading is a hypothesis at the sampling context rather
than a rewrite: there is no `.app` twin of `evalF_var_regs_blind` in the tree. -/
theorem cx_good_reading_exists_in_the_window
    (de : DefEnv) (F : Nat) (c : Ctx) (l : SProp') (st : SExpr) (pr : SProp') (o n s : Nat)
    (hpr : pr = SProp'.and l (SProp'.cmp CmpOp.ne
        (SExpr.bandRead Space.c cxOffsetE (cxOffsetE.add (SExpr.var "nA")) st) (SExpr.lit 0)))
    -- the offset and the width, read at `c` — where `eventWidth` is measured
    (hoc : SExpr.evalF de F c cxOffsetE = ((o : Nat) : ℂ))
    (hnc : SExpr.evalF de F c (SExpr.var "nA") = ((n : Nat) : ℂ))
    -- …and at the sampling context, where the predicate is evaluated
    (hob : SExpr.evalF de F
        { c with regs := fun k => Nat.testBit (Meaning.baseBitReading o) k } cxOffsetE
        = ((o : Nat) : ℂ))
    (hnb : SExpr.evalF de F
        { c with regs := fun k => Nat.testBit (Meaning.baseBitReading o) k } (SExpr.var "nA")
        = ((n : Nat) : ℂ))
    (hsb : SExpr.evalF de F
        { c with regs := fun k => Nat.testBit (Meaning.baseBitReading o) k } st
        = ((s : Nat) : ℂ))
    (hs : 0 < s) (hn : 0 < n) :
    Meaning.baseBitReading o < 2 ^ eventWidth de F c pr ∧
      SProp'.holds de F { c with regs := fun k => Nat.testBit (Meaning.baseBitReading o) k }
        (SProp'.cmp CmpOp.ne
          (SExpr.bandRead Space.c cxOffsetE (cxOffsetE.add (SExpr.var "nA")) st)
          (SExpr.lit 0)) := by
  -- the band is one the predicate names
  have hmem : (cxOffsetE, cxOffsetE.add (SExpr.var "nA")) ∈ pr.cBands := by
    rw [hpr]; simp [SProp'.cBands, SExpr.cBands]
  -- its endpoints, at `c` and at the sampling context
  have haddc : SExpr.evalF de F c (cxOffsetE.add (SExpr.var "nA")) = (((o + n : Nat)) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hoc, hnc]; push_cast; ring
  have haddb : SExpr.evalF de F
      { c with regs := fun k => Nat.testBit (Meaning.baseBitReading o) k }
      (cxOffsetE.add (SExpr.var "nA")) = (((o + n : Nat)) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hob, hnb]; push_cast; ring
  have hloc : toN (SExpr.evalF de F c cxOffsetE) = o := by
    rw [hoc]; simp only [toN, toI_natCast, Int.toNat_natCast]
  have hhic : toN (SExpr.evalF de F c (cxOffsetE.add (SExpr.var "nA"))) = o + n := by
    rw [haddc]; simp only [toN, toI_natCast, Int.toNat_natCast]
  obtain ⟨hlt, hne⟩ :=
    Meaning.eventWidth_admits_a_reading_that_sets_a_nonempty_bands_base de F c pr Space.c
      cxOffsetE (cxOffsetE.add (SExpr.var "nA")) st o (o + n) s hmem hloc hhic hob haddb hsb hs
      (by omega)
  refine ⟨hlt, ?_⟩
  show CmpOp.rel CmpOp.ne _ _
  have hz : toI (SExpr.evalF de F
      { c with regs := fun k => Nat.testBit (Meaning.baseBitReading o) k } (SExpr.lit 0)) = 0 := by
    conv_lhs => rw [SExpr.evalF]
    simp [toI]
  rw [hz]
  exact hne

/-- ★★ **AND THEREFORE §7c's CONCLUSION CANNOT BE DRAWN AGAIN.**  A good set containing this
reading is nonempty, so `S = ∅` is not forced — stated as the direct contradiction so the two
sections cannot both be cited. -/
theorem cx_good_set_is_not_forced_empty
    (de : DefEnv) (F : Nat) (c : Ctx) (pr : SProp') (o : Nat) (S : Finset Nat)
    (hin : Meaning.baseBitReading o ∈ S)
    (hlt : Meaning.baseBitReading o < 2 ^ eventWidth de F c pr) :
    S ≠ ∅ := by
  intro h
  simpa [h] using hin

/-! ## §8  THE AXIOM GATE -/

#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cxIQFTReq_names_its_unit
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cxIQFTReq_is_a_full_triple
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cxProg_calls_exactly_these_six_gadgets
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.specOutcomes_prPred_of_goodMass
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.specOutcomesOf_nil_of_goodMass
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cxExpMeasure_parse_shape
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cxExpMeasure_reads_its_binder
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_pred_second_conjunct_is_an_offset_band
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_guard_is_tt
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.bandRead_zero_from
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.bandRead_zero_from_at_zero
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.bandRead_zero_regs_is_the_zero_instance
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.testBit_false_from
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.eventProb_eq_zero_of_no_witness
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.eventProb_zeros_needs_more_than_this
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_pred_rejects_every_reading
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_outcomes_row_is_false_when_the_offset_reaches_the_event_width
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.blockCtx_regs_are_clear
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_offset_band_is_nonempty
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_refutation_hypotheses_are_unsatisfiable
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_good_set_is_empty_at_the_artifact_offsets
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_chain_mass_hypothesis_is_one_eighth_le_zero
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_good_reading_exists_in_the_window
#verify_clean FormalRV.Audit.CainXu2026.OutcomesChain.cx_good_set_is_not_forced_empty

/-! ## §9  THE DEPENDENCY MEASUREMENT (its output is quoted in §0b) -/

#deps_of cx_outcomes_row_is_false_when_the_offset_reaches_the_event_width on
  [cxTopReq, cxCosetPrepReq, cxHadamardsReq, cxModExpReq, cxIQFTReq, cxExpMeasureReq,
   bandRead_zero_from, testBit_false_from, eventProb_eq_zero_of_no_witness,
   cx_pred_rejects_every_reading, cx_guard_is_tt]

end FormalRV.Audit.CainXu2026.OutcomesChain
