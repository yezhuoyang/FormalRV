import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneSums

/-!
# The lane prime loop's spec row, as parsed

`prowL` is `gPrimesL`'s spec in the lane program, read off the file. Its `assumes` and `ensures`
families are `pInL`'s and `pOutL`'s (`prowL_assumes`, `prowL_ensures`), and its `requires`, at a
context, gives the lane facts (`lane_facts`): Gidney2025's one-prime scalars and the lanes' layout.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj cwE pW rs)
open PrimesFramed (pfam cw_at mt_at)
open HoareLoop1LookupContract (recordStride)

qparmspec_def prowL from
  "FormalRV/Audit/Gidney2025Fixed/Gidney2025FixedLanes.prog" for "gPrimesL"

theorem prowL_binders : prowL.binders = [("α", none)] := rfl
theorem prowL_given : prowL.given = none := rfl
theorem prowL_assumes : prowL.assumes = some { ket := pfam pInL } := rfl
theorem prowL_ensures : prowL.ensures = some { ket := pfam pOutL } := rfl

/-- the lanes' record top, from the parsed clause
`recBase + K·W1·(…) + cWidthPrimes(P + (P/K)(K − 1)) + P·rs ≤ recTop` -/
theorem rb3_le (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hp1 : 2 ≤ u "w1") (hp2 : 2 ≤ u "D")
    (hp8 : u "cl" ≤ u "D") (hp11 : 2 ≤ u "W3a") (hp25 : 0 < u "K")
    (h : SProp'.holds gDefs FL c (conj 49 prowL.requires)) :
    Concrete.rb3 u + u "P" * rs u ≤ u "recTop" := by
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have hw1 : u "w1" ≤ 2 ^ u "w1" := Nat.lt_two_pow_self.le
  have hK1 : 1 ≤ u "K" := hp25
  have hrw : 2 ≤ 2 ^ u "w1" - u "w1" + 2 * u "D" := by omega
  have hl : SExpr.evalF gDefs FL c (.mul (.var "K") (.mul (.var "W1")
      (.sub (.add (.sub (.pow (.lit 2) (.var "w1")) (.var "w1")) (.mul (.lit 2) (.var "D")))
        (.lit 2)))) = ((u "K" * (u "W1" * recordStride u) : Nat) : ℂ) := by
    unfold recordStride; valn hu, hu; all_goals omega
  have hn : SExpr.evalF gDefs (FL - 1) c (.add (.var "P") (.mul (.fdiv (.var "P") (.var "K"))
      (.sub (.var "K") (.lit 1)))) = ((u "P" + u "P" / u "K" * (u "K" - 1) : Nat) : ℂ) := by
    valn hu, hu; all_goals omega
  have hrs : SExpr.evalF gDefs FL c (.mul (.var "P") (.add (.mul (.sub (.var "W3a") (.lit 2))
      (.var "W3b")) (.lit 2))) = ((u "P" * rs u : Nat) : ℂ) := by
    unfold rs; valn hu, hu; all_goals omega
  have := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "recBase") hl)
      (cw_at FL hFL c u hu hp2 hp8 hp11 _ _ hn)) hrs) (VC "recTop") h
  unfold Concrete.rb3
  omega

section facts
variable (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c prowL.requires)
include hFL hu hr

/-- the lane prime loop's `requires`, in naturals -/
theorem lane_facts : Concrete.LaneFacts u := by
  have H (n : Nat) := holds_conj _ _ _ n _ hr
  have hp1 : 2 ≤ u "w1" := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 1)
  have hp2 : 2 ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 2)
  have hp8 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 8)
  have hp11 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 11)
  have hp25 : 0 < u "K" := lt_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 25)
  have hw1 : u "w1" ≤ 2 ^ u "w1" := Nat.lt_two_pow_self.le
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  refine
    { P_pos := lt_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 3)
      K_pos := hp25
      KP := eq_of_holds _ _ _ _ _ _ _ (by valn hu, hu; all_goals omega) (by valn hu, hu) (H 26)
      cl2 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 7)
      clD := hp8
      D2 := hp2
      W3a2 := hp11
      w3cl := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 13)
      w3D := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 14)
      W1pos := lt_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 0)
      w1two := hp1
      mW1 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 4)
      W1m := lt_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 5)
      off1 := eq_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 6)
      w4two := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 16)
      f1 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 17)
      ellW4 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 18)
      ell2 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 19)
      w3pos := lt_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 20)
      ellW3 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 12)
      trunc_f := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 24)
      mb_pos := lt_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 21)
      mb_f := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 22)
      mb_trunc := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 23)
      exp_dlog := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 35)
      dstride := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 27)
      dlog_acc := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 28)
      acc_buf := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 29)
      buf_res := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 30)
      res_help := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 38)
      resW := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 15)
      help_addr := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 39)
      res_pad := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 54)
      addr_pp3 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 40)
      addr_pp1 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 41)
      addr_pp4 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 42)
      pp_blk1 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 31)
      pp_blk3 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 32)
      pp_blk4 := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 33)
      blocks_top := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 34)
      top_cb := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 47)
      cb_rec := le_of_holds _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (VC "cb") (cw_at FL hFL c u hu hp2 hp8 hp11 _ _ (valN_var gDefs (FL - 1) c "P" _ (hu "P"))))
        (VC "recBase") (H 48)
      rb3_top := rb3_le FL hFL c u hu hp1 hp2 hp8 hp11 hp25 (H 49)
      recTop_dim := le_of_holds _ _ _ _ _ _ _ (by valn hu, hu) (by valn hu, hu) (H 50) }

end facts

#verify_clean rb3_le
#verify_clean lane_facts

end FormalRV.Audit.Gidney2025Fixed.Lanes
