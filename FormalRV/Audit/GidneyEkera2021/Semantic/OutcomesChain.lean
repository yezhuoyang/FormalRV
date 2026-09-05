import FormalRV.Audit.GidneyEkera2021.Resource.Bindings
import FormalRV.QParamSpec.OutcomesBornBound
import FormalRV.QParamSpec.Hoare.PreparedComposition
import FormalRV.QParamSpec.Basis.AncillaFreshness
import FormalRV.Verifier.DepGate

/-!
# GE program structure and retained outcome algebra

This module retains the exact eight-statement program decomposition, general prepared-row
bridges, and source regression pins. The former composite outcome wrapper was removed:
it assumed all seven composition junctions, eight body bridges, and the final Born bound,
and had no callers outside its own dependency gate. Those assumptions did not establish
an end-to-end result. Actual universal suffix contracts now live in `HoareProgram`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
-- ⚠ the general rules below belong in `QParamSpec.QParamSpec.Meaning`, beside the rules they are
--   the converses of; that namespace's own doubled component is the tree's, not this file's.
set_option linter.dupNamespace false

/-! ## §5a  THE GENERAL `outcomes` INTRODUCTION RULE, AND THE ROW ⟶ `runPost` BRIDGES

⚠ These go in `QParamSpec.QParamSpec.Meaning`, beside the rules they are the converses of, so that
no second `specOutcomesOf` vocabulary appears anywhere in the tree. -/

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Framework
open FormalRV.Framework.BaseCom

/-- ★★★★★★ **A `∀`-FREE `outcomes` ROW *IS* A BORN BOUND — IN BOTH DIRECTIONS.**

`specOutcomesOf_born_bound_nil` (`OutcomesBornBound.lean:60`) is the ⟶ half and is what the
capstone spends.  A lane that wants to CLOSE the row needs ⟵, and there was no such rule: the only
one in the tree was `vanillaShor_outcomes_row_of_bound` (`Vanilla/RequiresDecode.lean:990`), which
is written at `shShorReq` and at Shor's ONE-binder shape.  Stating it as an `iff` recovers the
shipped rule as `.mp`, so nothing is duplicated. -/
theorem specOutcomesOf_nil_iff_born_bound (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : b.binders = []) (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound) :
    specOutcomesOf b de fuel c dim C
      ↔ (SProp'.holds de fuel c b.requires.guard →
          (SExpr.evalF de fuel c bound).re
            ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re) := by
  simp only [specOutcomesOf, hbind, underBinders, hass, specOutcomes, hout,
    outcomesHolds, CmpOp.relR, rowOutputState]

/-- ★★★★★★ **THE INTRODUCTION RULE** — what a lane closing the column actually cites. -/
theorem specOutcomesOf_of_born_bound_nil (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : b.binders = []) (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (h : SProp'.holds de fuel c b.requires.guard →
      (SExpr.evalF de fuel c bound).re
        ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re) :
    specOutcomesOf b de fuel c dim C :=
  (specOutcomesOf_nil_iff_born_bound b de fuel c dim C pre pr bound hbind hass hout).mpr h

/-- ⚠ **THE SHIPPED ELIMINATION RULE IS THIS `iff`'s `.mp`** — statement copied CHARACTER FOR
CHARACTER from `specOutcomesOf_born_bound_nil`, so the pin below can be `rfl`. -/
theorem born_bound_nil_via_iff (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : b.binders = []) (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hg : SProp'.holds de fuel c b.requires.guard)
    (hrow : specOutcomesOf b de fuel c dim C) :
    (SExpr.evalF de fuel c bound).re
      ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re :=
  (specOutcomesOf_nil_iff_born_bound b de fuel c dim C pre pr bound hbind hass hout).mp hrow hg

/-- ★★★★★★ **THE PIN.**  The two inhabit the SAME proposition, so no rule was added. -/
theorem shipped_elim_is_the_iff_mp :
    @specOutcomesOf_born_bound_nil = @born_bound_nil_via_iff := rfl

/-! ### ROW ⟶ `runPost` — the two binder shapes this artifact uses

`specTriple` IS `underBinders` of `runPost` (`specTriple_eq_runPost`, `rfl`).  These peel the
prefix at the two shapes `60_GE2021.prog` actually has, so a caller can hand a row to a
composition rule that speaks `runPost`. -/

/-- a `∀`-free block's row IS its `runPost`. -/
theorem runPost_of_row_nil {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} (hb : B.binders = [])
    (h : specTriple B de fuel c dim C) :
    runPost de fuel c dim B.assumes B.ensures C := by
  rw [specTriple_eq_runPost, hb] at h
  exact h

/-- …and back. -/
theorem row_nil_of_runPost {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} (hb : B.binders = [])
    (h : runPost de fuel c dim B.assumes B.ensures C) :
    specTriple B de fuel c dim C := by
  rw [specTriple_eq_runPost, hb]
  exact h

/-- a ONE-binder block's row, at one admissible instantiation of the binder.

⚠ The `runPost` is read in the EXTENDED context.  `gIdealIQFT`, `gExpAllMeasure` and `readout` all
open with `∀ e < 2^(numMults*wExp)` / `∀ u < 2^regWidth(…)`; dropping that prefix instead of
instantiating it is the `specFreeName` vacuity — an unbound name evaluates to `0`. -/
theorem runPost_of_row_one {B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C : BaseCom dim} {v : String} {bd : SExpr}
    (hb : B.binders = [(v, some bd)])
    (j : Nat) (hj : j < toN (SExpr.evalF de fuel c bd))
    (h : specTriple B de fuel c dim C) :
    runPost de fuel (c.withVar v ((j : Nat) : ℂ)) dim B.assumes B.ensures C := by
  rw [specTriple_eq_runPost, hb] at h
  exact h j hj

end FormalRV.QParamSpec.QParamSpec.Meaning

namespace FormalRV.Audit.GidneyEkera2021.OutcomesChain

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Audit.GidneyEkera2021.ResourceProof
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisAncillaFreshness (lower_seq_inv)

/-! ## §1  THE PARSE — the four reachable blocks `Resource/Bindings.lean` does not already bind

The other seventeen (`geTopReq`, `geCosetReq`, `geHadamardsReq`, `geMulLowReq`, `geModExpReq`,
`geMulAddReq`, `geLaRwAtReq`, `geCopyWindowReq`, `geLaRunwayReq`, `geRunwayAddReq`, `geQROMReq`,
`geUnlookReq`, `gePPReq`, `geMPFReq`, `geIQFTReq`, `geExpMeasReq`, `geReadoutReq`) come from
`Resource/Bindings.lean`, which also owns the checked program binding `geProgC`.
After `.prog` edits, run `python scripts/build_hoare.py` from the repository root. -/

qparmspec_def geMulRwReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "gMultiplicationRwLoaded"
qparmspec_def geUppRowReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "ge2021UnlookPhaseup"
qparmspec_def gePPRelRowReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "powerProductRelease"
qparmspec_def geIQRRowReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "gIdealIQFTRead"

/-- ★ every block cited below names the unit it claims to be about. -/
theorem the_twenty_rows_name_their_units :
    geCosetReq.unit = "cosetPrepFromZero" ∧ geHadamardsReq.unit = "hadamards"
  ∧ geMulLowReq.unit = "mulFromLowConst" ∧ geModExpReq.unit = "gModExpIdealLoaded"
  ∧ geMulRwReq.unit = "gMultiplicationRwLoaded" ∧ geMulAddReq.unit = "gMultiplyAddRwLoaded"
  ∧ geLaRwAtReq.unit = "gLaRwAtLoaded" ∧ geCopyWindowReq.unit = "copyWindowTo"
  ∧ geLaRunwayReq.unit = "gLaRunwayAt" ∧ geRunwayAddReq.unit = "gRunwayAdd"
  ∧ geQROMReq.unit = "unaryQROMSegCoh" ∧ geUppRowReq.unit = "ge2021UnlookPhaseup"
  ∧ geUnlookReq.unit = "ge2021Unlookup" ∧ gePPReq.unit = "powerProduct"
  ∧ gePPRelRowReq.unit = "powerProductRelease" ∧ geMPFReq.unit = "maskedPhaseFlips"
  ∧ geIQFTReq.unit = "gIdealIQFT" ∧ geIQRRowReq.unit = "gIdealIQFTRead"
  ∧ geExpMeasReq.unit = "gExpAllMeasure" ∧ geReadoutReq.unit = "readout" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## §1b  THE TOP BLOCK'S PARSE, PINNED

⚠ Every one of these is `rfl` against `60_GE2021.prog`, so a drifting artifact breaks THIS file
before it can silently weaken the theorem below. -/

theorem geTopReq_binders_nil : geTopReq.binders = [] := rfl

/-- ★★ the top block's `requires` is a CONJUNCTION, not an implication, so `specOutcomesOf`'s
guard (`SProp'.guard`, added 2026-08-31) is `tt` here and the `outcomes` column is claimed
unconditionally.  ⚠ Vanilla Shor's is NOT — its guard is `BasicSetting(…)`, which is why the two
capstone routes have different shapes. -/
theorem geTopReq_guard_is_tt : geTopReq.requires.guard = SProp'.tt := rfl

/-- ★★★ the `outcomes` column, as parsed: `Pr[ … ] ≥ 1/8`.  The `≥` and the `1/8` are the
artifact's, spelled here so a change to either breaks this line. -/
theorem geTopReq_outcomes_is_a_prPred_ge_one_eighth :
    ∃ pr : SProp',
      geTopReq.outcomes
        = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, rfl⟩

/-- ⚠ ANTI-VACUITY.  `outcomesHolds Outcomes.none` is `True`; this says the column is not that. -/
theorem geTopReq_outcomes_is_not_none : geTopReq.outcomes ≠ Outcomes.none := by
  obtain ⟨_, h⟩ := geTopReq_outcomes_is_a_prPred_ge_one_eighth
  rw [h]
  intro hh
  exact Outcomes.noConfusion hh

theorem geTopReq_is_a_full_triple :
    (geTopReq.assumes.isSome && geTopReq.ensures.isSome) = true := rfl

/-- ★ the parsed bound really is one eighth. -/
theorem geTopBound_re (de : DefEnv) (F : Nat) (c : Ctx) :
    (SExpr.evalF de F c ((SExpr.lit 1).div (SExpr.lit 8))).re = 1 / 8 := by
  simp [SExpr.evalF]

/-! ## §2  THE PROGRAM BODY — EIGHT STATEMENTS, AND THE EIGHT PIECES IT LOWERS TO -/

/-- the `k`-th tail of a right-nested `⨾` chain. -/
def tailAt : Nat → Circ → Circ
  | 0,     c            => c
  | n + 1, Circ.seq _ b => tailAt n b
  | _ + 1, c            => c

/-- the `k`-th statement of a right-nested `⨾` chain. -/
def stmtAt (k : Nat) (c : Circ) : Circ :=
  match tailAt k c with
  | Circ.seq a _ => a
  | d            => d

/-- ★ the `k`-th statement of `ge2021Ideal`'s body, READ OFF THE PARSE (`prog_def geProgC`). -/
def geS (k : Nat) : Circ := stmtAt k geProgC

/-- ★★★★ **THE BODY IS EIGHT STATEMENTS** — `rfl` against the artifact. -/
theorem geProgC_is_eight :
    geProgC
      = (geS 0 ⨾ (geS 1 ⨾ (geS 2 ⨾ (geS 3 ⨾ (geS 4 ⨾ (geS 5 ⨾ (geS 6 ⨾ geS 7))))))) := rfl

/-- the callee a statement names, or `""` when the statement is not a call at all. -/
def calleeName : Circ → String
  | Circ.call n _ _ => n
  | _               => ""

/-- ★★★★★ **AND WHICH GADGET EACH ONE NAMES.**  This is what makes "the gadget's row" below refer
to the gadget the program actually calls; the argument lists stay existential because a call site's
arguments enter through the per-call `Ctx`, not through this pin. -/
theorem geS_are_the_eight_calls :
    (∃ a m, geS 0 = Circ.call "cosetPrepFromZero" a m)
  ∧ (∃ a m, geS 1 = Circ.call "cosetPrepFromZero" a m)
  ∧ (∃ a m, geS 2 = Circ.call "hadamards" a m)
  ∧ (∃ e,   geS 3 = Circ.X e)
  ∧ (∃ a m, geS 4 = Circ.call "gModExpIdealLoaded" a m)
  ∧ (∃ a m, geS 5 = Circ.call "gIdealIQFT" a m)
  ∧ (∃ a m, geS 6 = Circ.call "gExpAllMeasure" a m)
  ∧ (∃ a m, geS 7 = Circ.call "readout" a m) :=
  ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, rfl⟩,
   ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

/-- ⚠⚠⚠ **THE FOURTH STATEMENT IS A BARE GATE, NOT A CALL** — so there is no gadget, and hence no
`spec` block, for the chain to consume at that step. -/
theorem geS_3_is_a_bare_gate : geS 3 = Circ.X (GExpr.var "ctrl") := rfl

/-- ★★★★ …stated once more as the CALLEE-NAME table of the whole body.  ⚠ The empty string at
index 3 is `X(ctrl)`: not a call, hence no gadget and no `spec`. -/
theorem geS_callee_names :
    calleeName (geS 0) = "cosetPrepFromZero" ∧ calleeName (geS 1) = "cosetPrepFromZero"
  ∧ calleeName (geS 2) = "hadamards" ∧ calleeName (geS 3) = ""
  ∧ calleeName (geS 4) = "gModExpIdealLoaded" ∧ calleeName (geS 5) = "gIdealIQFT"
  ∧ calleeName (geS 6) = "gExpAllMeasure" ∧ calleeName (geS 7) = "readout" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠⚠ …and the file's `holdCtrl` gadget — whose body is exactly that `X` and which DOES carry a
`spec` — is never called by the program, at any statement.  Its row is therefore dead text: it
cannot enter this chain. -/
theorem holdCtrl_is_unreachable_from_the_program (k : Nat) (hk : k < 8) :
    calleeName (geS k) ≠ "holdCtrl" := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := geS_callee_names
  interval_cases k
  · rw [h0]; decide
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide
  · rw [h5]; decide
  · rw [h6]; decide
  · rw [h7]; decide

/-- ★★★ the elaborator peels one `⨾` per unit of fuel, so eight statements need eight peels. -/
theorem geProgC_elab_split (F : Nat) (env : VarEnv) :
    elabAt geGadgets [] (F + 8) env geProgC
      = (elabAt geGadgets [] (F + 7) env (geS 0)
        ⨾ (elabAt geGadgets [] (F + 6) env (geS 1)
        ⨾ (elabAt geGadgets [] (F + 5) env (geS 2)
        ⨾ (elabAt geGadgets [] (F + 4) env (geS 3)
        ⨾ (elabAt geGadgets [] (F + 3) env (geS 4)
        ⨾ (elabAt geGadgets [] (F + 2) env (geS 5)
        ⨾ (elabAt geGadgets [] (F + 1) env (geS 6)
        ⨾  elabAt geGadgets [] (F + 1) env (geS 7)))))))) := rfl

/-- ★★★★★★ **THE LOWERED PROGRAM IS THE EIGHT PIECES, IN ORDER.**  Derived, not assumed:
`lower_seq_inv` seven times over the split above.  ⇒ any claim about `C` below is a claim about the
artifact's own circuit. -/
theorem geProgC_lowers_to_eight (F dim : Nat) (env venv : VarEnv) (C : BaseCom dim)
    (hC : (elabAt geGadgets [] (F + 8) env geProgC).toBaseCom [] dim venv 0 = some C) :
    ∃ C1 C2 C3 C4 C5 C6 C7 C8 : BaseCom dim,
      (elabAt geGadgets [] (F + 7) env (geS 0)).toBaseCom [] dim venv 0 = some C1
      ∧ (elabAt geGadgets [] (F + 6) env (geS 1)).toBaseCom [] dim venv 0 = some C2
      ∧ (elabAt geGadgets [] (F + 5) env (geS 2)).toBaseCom [] dim venv 0 = some C3
      ∧ (elabAt geGadgets [] (F + 4) env (geS 3)).toBaseCom [] dim venv 0 = some C4
      ∧ (elabAt geGadgets [] (F + 3) env (geS 4)).toBaseCom [] dim venv 0 = some C5
      ∧ (elabAt geGadgets [] (F + 2) env (geS 5)).toBaseCom [] dim venv 0 = some C6
      ∧ (elabAt geGadgets [] (F + 1) env (geS 6)).toBaseCom [] dim venv 0 = some C7
      ∧ (elabAt geGadgets [] (F + 1) env (geS 7)).toBaseCom [] dim venv 0 = some C8
      ∧ C = Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4
              (Com.useq C5 (Com.useq C6 (Com.useq C7 C8)))))) := by
  rw [geProgC_elab_split] at hC
  obtain ⟨C1, R1, h1, hr1, rfl⟩ := lower_seq_inv [] hC
  obtain ⟨C2, R2, h2, hr2, rfl⟩ := lower_seq_inv [] hr1
  obtain ⟨C3, R3, h3, hr3, rfl⟩ := lower_seq_inv [] hr2
  obtain ⟨C4, R4, h4, hr4, rfl⟩ := lower_seq_inv [] hr3
  obtain ⟨C5, R5, h5, hr5, rfl⟩ := lower_seq_inv [] hr4
  obtain ⟨C6, R6, h6, hr6, rfl⟩ := lower_seq_inv [] hr5
  obtain ⟨C7, C8, h7, h8, rfl⟩ := lower_seq_inv [] hr6
  exact ⟨C1, C2, C3, C4, C5, C6, C7, C8, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩

/-- The two coset calls bind the same formal offset to different values. -/
theorem two_call_sites_need_two_contexts (c : Ctx) :
    (c.withVar "k" (1 : ℂ)).lookupVar "k" ≠ (c.withVar "k" (0 : ℂ)).lookupVar "k" := by
  simp [Ctx.withVar, Ctx.lookupVar]
end FormalRV.Audit.GidneyEkera2021.OutcomesChain

/-! ## §G  THE AXIOM GATE -/

#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.specOutcomesOf_nil_iff_born_bound
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.specOutcomesOf_of_born_bound_nil
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.born_bound_nil_via_iff
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.shipped_elim_is_the_iff_mp
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.runPost_of_row_nil
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.row_nil_of_runPost
#verify_clean FormalRV.QParamSpec.QParamSpec.Meaning.runPost_of_row_one
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.the_twenty_rows_name_their_units
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geTopReq_binders_nil
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geTopReq_guard_is_tt
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geTopReq_outcomes_is_a_prPred_ge_one_eighth
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geTopReq_outcomes_is_not_none
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geTopReq_is_a_full_triple
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geTopBound_re
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geProgC_is_eight
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geS_are_the_eight_calls
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geS_3_is_a_bare_gate
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geS_callee_names
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.holdCtrl_is_unreachable_from_the_program
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geProgC_elab_split
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.geProgC_lowers_to_eight
#verify_clean FormalRV.Audit.GidneyEkera2021.OutcomesChain.two_call_sites_need_two_contexts
