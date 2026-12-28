import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareSuccessBound
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareRecoverEvent
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Outcomes.HoareRecoverEvent

/-!
# Cain–Xu readout event through the shared recoverable event

This module interprets Cain–Xu's named outcome through the shared recoverable record event. The top
`outcomes` text is GE2021's (`outcomes_shape`): the probability of
`ehRecoverable(ehM, ehL, ehD, ehA, ehR0, c[…, … + nA), c[… + nA, … + nA + ehL))` is at least
`1 - ehTail(ehM, ehL, ehA, ehR0) - 1/2^ehB`. The module checks both the predicate and its physical
observation window (`event_holds_same`, `event_width_same`, `event_probability_same`), evaluates the parsed
bound (`recBound_value`), and proves `probability_eq_records_of_top`: the parsed probability is exactly the
selected exponent-record marginal.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CainXu2026.HoareReadoutEvent
open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest ehTailBody evalF_ehTail)
open FormalRV.Shor.EkeraHastad.Recover (ehTail)
open GidneyEkera2021.HoareReadoutEvent
  (eventRec recBound firstWord secondWordNE readStart firstWord_shape readStart_shape)
open HoareSuccessBound (goodWord)
open HoareTerminalAdmission
open GidneyEkera2021.HoareFinalCleanupRequires (measurementBase)
open ProgramProof (cxDefs cxTopReq)

/-- CainXu's top `outcomes` is GE2021's recoverable-event text -/
theorem outcomes_shape : cxTopReq.outcomes = .prPred eventRec .ge recBound := rfl

theorem event_holds_same (F : Nat) (c : Ctx) :
    SProp'.holds cxDefs (F + 6) c eventRec ↔
      SProp'.holds GidneyEkera2021.ResourceProof.geDefs (F + 6) c eventRec := by
  simp [eventRec, recoverableTest, firstWord_shape, secondWordNE, readStart_shape,
    SProp'.holds, SExpr.evalF, cxDefs, GidneyEkera2021.ResourceProof.geDefs, Ctx.lookupVar]

theorem event_width_same (F : Nat) (c : Ctx) :
    eventWidth cxDefs (F + 6) c eventRec =
      eventWidth GidneyEkera2021.ResourceProof.geDefs (F + 6) c eventRec := by
  simp [eventWidth, eventRec, recoverableTest, firstWord_shape, secondWordNE, readStart_shape,
    SProp'.cBands, SExpr.cBands, SExpr.evalF, cxDefs, GidneyEkera2021.ResourceProof.geDefs,
    Ctx.lookupVar]

theorem event_probability_same (F : Nat) (c : Ctx) (dim : Nat) (ρ : DensityMat dim) :
    eventProb cxDefs (F + 6) c dim ρ eventRec =
      eventProb GidneyEkera2021.ResourceProof.geDefs (F + 6) c dim ρ eventRec := by
  simp only [eventProb, event_width_same, eventProbAtWidth, event_holds_same]

theorem cx_ehTail_definition : cxDefs.find? (fun p => p.1 == "ehTail") =
    some ("ehTail",
      { params := ["m", "l", "A", "r"]
        second := []
        body := ehTailBody "m" "l" "A" "r" }) := rfl

/-- The parsed bound is `1 − ehTail − 1/2^ehB`. -/
theorem recBound_value (F : Nat) (c : Ctx) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ)) :
    (SExpr.evalF cxDefs (F + 1) c recBound).re = 1 - ehTail ℓ m A r - 1 / 2 ^ B := by
  have ht := evalF_ehTail cxDefs F c _ _ _ _ m ℓ A r h5 cx_ehTail_definition
    (by rw [evalF_var_any, hM]) (by rw [evalF_var_any, hL]) (by rw [evalF_var_any, hA])
    (by rw [evalF_var_any, hR])
  have hp : SExpr.evalF cxDefs (F + 1) c (.pow (.lit 2) (.var "ehB")) = ((2 : ℂ) ^ B) := by
    rw [evalF_pow_any, evalF_lit_any, evalF_var_any, hB, toI_natCast, zpow_natCast]
    norm_num
  have hd : SExpr.evalF cxDefs (F + 1) c (.div (.lit 1) (.pow (.lit 2) (.var "ehB"))) =
      1 / (2 : ℂ) ^ B := by
    simp only [SExpr.evalF] at hp ⊢
    rw [hp]
    norm_num
  unfold recBound
  rw [evalF_sub_any, evalF_sub_any, evalF_lit_any, ht, hd]
  have h1 : (1 : ℂ) / (2 : ℂ) ^ B = ((1 / 2 ^ B : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  simp

/-- The parsed probability is exactly the selected exponent-record marginal. -/
theorem probability_eq_records_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 6) c cxTopReq.requires)
    (hbase : c.recBase = v "ctrlWire" + 1) (ρ : DensityMat (v "dim")) :
    (eventProb cxDefs (F + 6) c (v "dim") ρ eventRec).re =
      ∑ word ∈ Finset.range (2 ^ (v "nA" + v "ehL")),
        if goodWord v word then
          (bandReadsProb (v "dim") ((List.range (v "nA" + v "ehL")).map
            (fun j ↦ measurementBase (terminalValues v) + j)) word ρ).re else 0 := by
  have hg := terminal_geometry_of_top (F + 1) c v hv htop
  have hfit := hg.records_fit
  simp only [terminalValues, String.reduceEq, ↓reduceIte] at hfit
  rw [event_probability_same,
    GidneyEkera2021.HoareReadoutEvent.eventProb_eq_exponent_band_of_geometryRec F c
      (v "dim") (v "wExp") (v "wMul") (v "W") (v "numMults") (v "numWinMul")
      (v "nA") (v "ehM") (v "ehL") (v "ehD") (v "ehA") (v "ehR0") (hv "wExp") (hv "wMul")
      (hv "W") (hv "numMults") (hv "numWinMul") (hv "nA") (hv "ehM") (hv "ehL") (hv "ehD")
      (hv "ehA") (hv "ehR0") (by rw [hbase]; omega)]
  simp only [Complex.re_sum, apply_ite, Complex.zero_re]
  apply Finset.sum_congr rfl
  intro word _
  simp only [goodWord]
  refine if_congr Iff.rfl ?_ rfl
  congr 3
  simp [measurementBase, terminalValues, hbase]

#verify_clean outcomes_shape
#verify_clean event_holds_same
#verify_clean event_width_same
#verify_clean event_probability_same
#verify_clean recBound_value
#verify_clean probability_eq_records_of_top
end FormalRV.Audit.CainXu2026.HoareReadoutEvent
