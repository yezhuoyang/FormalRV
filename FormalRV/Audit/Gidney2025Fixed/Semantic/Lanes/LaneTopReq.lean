import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxReq
import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopReq

/-!
# The lane program's top row, as parsed

`trowL` is the lane program's `gidney2025lanes` spec, read off the file. Its binders, `assumes`,
`ensures` and `outcomes` are Gidney2025's top row's (`trowL_assumes`, ...). Its `requires` gives
Gidney2025's top `requires` (`top_req_ofL`: every clause verbatim but the record top, which the lanes'
larger record top bounds) and the lane approximate modexp's `requires` at its call context
(`top_req_approxL`: a clause of Gidney2025's `gApproxModexp` requirement there, or a lane clause
verbatim).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj)
open PrimesFramed (holds_of_conjs nconj holds_agree envOK_loop)
open TopFramed (cA ag_cA)

qparmspec_def trowL from
  "FormalRV/Audit/Gidney2025Fixed/Gidney2025FixedLanes.prog" for "gidney2025lanes"

theorem trowL_binders : trowL.binders = [] := rfl
theorem trowL_given : trowL.given = none := rfl
theorem trowL_assumes : trowL.assumes = TopFramed.trow.assumes := rfl
theorem trowL_ensures : trowL.ensures = TopFramed.trow.ensures := rfl
theorem trowL_outcomes : trowL.outcomes = TopFramed.trow.outcomes := rfl
theorem nconj_tL : nconj trowL.requires = 78 := rfl

section req
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c trowL.requires)
include hFL hu hr

/-- Gidney2025's top `requires`, from the lane top's -/
theorem top_req_ofL : SProp'.holds gDefs FL c TopFramed.trow.requires := by
  have H (n : Nat) := holds_conj _ _ _ n _ hr
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  have hp1 : 2 ≤ u "w1" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w1") (H 19)
  have hp0 : 2 ≤ u "cl" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "cl") (H 0)
  have hp8 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (VC "cl") (VC "D") (H 1)
  have hp2 : 2 ≤ u "D" := by omega
  have hp11 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "W3a") (H 10)
  have hp48 : 0 < u "K" := lt_of_holds _ _ _ _ _ _ _ (L 0) (VC "K") (H 48)
  refine holds_of_conjs _ _ _ _ (fun j hj ↦ ?_)
  rw [TopFramed.nconj_t] at hj
  interval_cases j
  · rw [show conj 0 TopFramed.trow.requires = conj 0 trowL.requires from rfl]; exact H 0
  · rw [show conj 1 TopFramed.trow.requires = conj 1 trowL.requires from rfl]; exact H 1
  · rw [show conj 2 TopFramed.trow.requires = conj 2 trowL.requires from rfl]; exact H 2
  · rw [show conj 3 TopFramed.trow.requires = conj 3 trowL.requires from rfl]; exact H 3
  · rw [show conj 4 TopFramed.trow.requires = conj 4 trowL.requires from rfl]; exact H 4
  · rw [show conj 5 TopFramed.trow.requires = conj 5 trowL.requires from rfl]; exact H 5
  · rw [show conj 6 TopFramed.trow.requires = conj 6 trowL.requires from rfl]; exact H 6
  · rw [show conj 7 TopFramed.trow.requires = conj 7 trowL.requires from rfl]; exact H 7
  · rw [show conj 8 TopFramed.trow.requires = conj 8 trowL.requires from rfl]; exact H 8
  · rw [show conj 9 TopFramed.trow.requires = conj 9 trowL.requires from rfl]; exact H 9
  · rw [show conj 10 TopFramed.trow.requires = conj 10 trowL.requires from rfl]; exact H 10
  · rw [show conj 11 TopFramed.trow.requires = conj 11 trowL.requires from rfl]; exact H 11
  · rw [show conj 12 TopFramed.trow.requires = conj 12 trowL.requires from rfl]; exact H 12
  · rw [show conj 13 TopFramed.trow.requires = conj 13 trowL.requires from rfl]; exact H 13
  · rw [show conj 14 TopFramed.trow.requires = conj 14 trowL.requires from rfl]; exact H 14
  · rw [show conj 15 TopFramed.trow.requires = conj 15 trowL.requires from rfl]; exact H 15
  · rw [show conj 16 TopFramed.trow.requires = conj 16 trowL.requires from rfl]; exact H 16
  · rw [show conj 17 TopFramed.trow.requires = conj 17 trowL.requires from rfl]; exact H 17
  · rw [show conj 18 TopFramed.trow.requires = conj 18 trowL.requires from rfl]; exact H 18
  · rw [show conj 19 TopFramed.trow.requires = conj 19 trowL.requires from rfl]; exact H 19
  · rw [show conj 20 TopFramed.trow.requires = conj 20 trowL.requires from rfl]; exact H 20
  · rw [show conj 21 TopFramed.trow.requires = conj 21 trowL.requires from rfl]; exact H 21
  · rw [show conj 22 TopFramed.trow.requires = conj 22 trowL.requires from rfl]; exact H 22
  · rw [show conj 23 TopFramed.trow.requires = conj 23 trowL.requires from rfl]; exact H 23
  · rw [show conj 24 TopFramed.trow.requires = conj 24 trowL.requires from rfl]; exact H 24
  · rw [show conj 25 TopFramed.trow.requires = conj 25 trowL.requires from rfl]; exact H 25
  · rw [show conj 26 TopFramed.trow.requires = conj 26 trowL.requires from rfl]; exact H 26
  · rw [show conj 27 TopFramed.trow.requires = conj 27 trowL.requires from rfl]; exact H 27
  · rw [show conj 28 TopFramed.trow.requires = conj 28 trowL.requires from rfl]; exact H 28
  · rw [show conj 29 TopFramed.trow.requires = conj 29 trowL.requires from rfl]; exact H 29
  · rw [show conj 30 TopFramed.trow.requires = conj 30 trowL.requires from rfl]; exact H 30
  · rw [show conj 31 TopFramed.trow.requires = conj 31 trowL.requires from rfl]; exact H 31
  · rw [show conj 32 TopFramed.trow.requires = conj 32 trowL.requires from rfl]; exact H 32
  · rw [show conj 33 TopFramed.trow.requires = conj 33 trowL.requires from rfl]; exact H 33
  · rw [show conj 34 TopFramed.trow.requires = conj 34 trowL.requires from rfl]; exact H 34
  · rw [show conj 35 TopFramed.trow.requires = conj 35 trowL.requires from rfl]; exact H 35
  · rw [show conj 36 TopFramed.trow.requires = conj 36 trowL.requires from rfl]; exact H 36
  · rw [show conj 37 TopFramed.trow.requires = conj 37 trowL.requires from rfl]; exact H 37
  · rw [show conj 38 TopFramed.trow.requires = conj 38 trowL.requires from rfl]; exact H 38
  · rw [show conj 39 TopFramed.trow.requires = conj 39 trowL.requires from rfl]; exact H 39
  · rw [show conj 40 TopFramed.trow.requires = conj 40 trowL.requires from rfl]; exact H 40
  · rw [show conj 41 TopFramed.trow.requires = conj 41 trowL.requires from rfl]; exact H 41
  · rw [show conj 42 TopFramed.trow.requires = conj 42 trowL.requires from rfl]; exact H 42
  · rw [show conj 43 TopFramed.trow.requires = conj 43 trowL.requires from rfl]; exact H 43
  · rw [show conj 44 TopFramed.trow.requires = conj 44 trowL.requires from rfl]; exact H 44
  · rw [show conj 45 TopFramed.trow.requires = conj 45 trowL.requires from rfl]; exact H 45
  · rw [show conj 46 TopFramed.trow.requires = conj 46 trowL.requires from rfl]; exact H 46
  · rw [show conj 47 TopFramed.trow.requires = conj 47 trowL.requires from rfl]; exact H 47
  · have h58 : SProp'.holds gDefs FL c (conj 49 prowL.requires) := H 58
    have := rb3_le FL (by omega) c u hu hp1 hp2 hp8 hp11 hp48 h58
    unfold Concrete.rb3 at this
    exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "recBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (VC "P") (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (VC "W3a") (L 2) hp11) (VC "W3b")) (L 2)))) (VC "recTop")
      (by unfold OnePrimeFramed.rs at this; omega)
  · rw [show conj 49 TopFramed.trow.requires = conj 59 trowL.requires from rfl]; exact H 59
  · rw [show conj 50 TopFramed.trow.requires = conj 60 trowL.requires from rfl]; exact H 60
  · rw [show conj 51 TopFramed.trow.requires = conj 61 trowL.requires from rfl]; exact H 61
  · rw [show conj 52 TopFramed.trow.requires = conj 62 trowL.requires from rfl]; exact H 62
  · rw [show conj 53 TopFramed.trow.requires = conj 63 trowL.requires from rfl]; exact H 63
  · rw [show conj 54 TopFramed.trow.requires = conj 64 trowL.requires from rfl]; exact H 64
  · rw [show conj 55 TopFramed.trow.requires = conj 65 trowL.requires from rfl]; exact H 65
  · rw [show conj 56 TopFramed.trow.requires = conj 66 trowL.requires from rfl]; exact H 66
  · rw [show conj 57 TopFramed.trow.requires = conj 67 trowL.requires from rfl]; exact H 67
  · rw [show conj 58 TopFramed.trow.requires = conj 68 trowL.requires from rfl]; exact H 68
  · rw [show conj 59 TopFramed.trow.requires = conj 72 trowL.requires from rfl]; exact H 72
  · rw [show conj 60 TopFramed.trow.requires = conj 73 trowL.requires from rfl]; exact H 73
  · rw [show conj 61 TopFramed.trow.requires = conj 74 trowL.requires from rfl]; exact H 74
  · rw [show conj 62 TopFramed.trow.requires = conj 75 trowL.requires from rfl]; exact H 75
  · rw [show conj 63 TopFramed.trow.requires = conj 76 trowL.requires from rfl]; exact H 76
  · rw [show conj 64 TopFramed.trow.requires = conj 77 trowL.requires from rfl]; exact H 77

/-- the lane approximate modexp's `requires` at its call context, from the lane top's -/
theorem top_req_approxL : SProp'.holds gDefs FL (cA c u) arowL.requires := by
  have ha := TopFramed.top_req_approx FL hFL c u hu (top_req_ofL FL hFL c u hu hr)
  have T (i : Nat) (h : OnePrimeFramed.Subst.okP gDefs ["cb"] [] [] (conj i trowL.requires) = true) :
      SProp'.holds gDefs FL (cA c u) (conj i trowL.requires) :=
    (holds_agree ["cb"] envOK_loop FL _ h (cA c u) c (ag_cA c u)).mpr (holds_conj _ _ _ i _ hr)
  refine holds_of_conjs _ _ _ _ (fun j hj ↦ ?_)
  rw [show nconj arowL.requires = 62 from rfl] at hj
  interval_cases j
  · rw [show conj 0 arowL.requires = conj 0 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 0 _ ha
  · rw [show conj 1 arowL.requires = conj 1 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 1 _ ha
  · rw [show conj 2 arowL.requires = conj 2 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 2 _ ha
  · rw [show conj 3 arowL.requires = conj 3 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 3 _ ha
  · rw [show conj 4 arowL.requires = conj 4 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 4 _ ha
  · rw [show conj 5 arowL.requires = conj 5 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 5 _ ha
  · rw [show conj 6 arowL.requires = conj 6 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 6 _ ha
  · rw [show conj 7 arowL.requires = conj 7 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 7 _ ha
  · rw [show conj 8 arowL.requires = conj 8 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 8 _ ha
  · rw [show conj 9 arowL.requires = conj 9 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 9 _ ha
  · rw [show conj 10 arowL.requires = conj 10 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 10 _ ha
  · rw [show conj 11 arowL.requires = conj 11 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 11 _ ha
  · rw [show conj 12 arowL.requires = conj 12 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 12 _ ha
  · rw [show conj 13 arowL.requires = conj 13 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 13 _ ha
  · rw [show conj 14 arowL.requires = conj 14 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 14 _ ha
  · rw [show conj 15 arowL.requires = conj 15 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 15 _ ha
  · rw [show conj 16 arowL.requires = conj 16 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 16 _ ha
  · rw [show conj 17 arowL.requires = conj 17 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 17 _ ha
  · rw [show conj 18 arowL.requires = conj 18 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 18 _ ha
  · rw [show conj 19 arowL.requires = conj 19 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 19 _ ha
  · rw [show conj 20 arowL.requires = conj 20 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 20 _ ha
  · rw [show conj 21 arowL.requires = conj 21 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 21 _ ha
  · rw [show conj 22 arowL.requires = conj 22 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 22 _ ha
  · rw [show conj 23 arowL.requires = conj 23 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 23 _ ha
  · rw [show conj 24 arowL.requires = conj 24 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 24 _ ha
  · rw [show conj 25 arowL.requires = conj 25 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 25 _ ha
  · rw [show conj 26 arowL.requires = conj 26 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 26 _ ha
  · rw [show conj 27 arowL.requires = conj 27 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 27 _ ha
  · rw [show conj 28 arowL.requires = conj 28 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 28 _ ha
  · rw [show conj 29 arowL.requires = conj 29 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 29 _ ha
  · rw [show conj 30 arowL.requires = conj 30 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 30 _ ha
  · rw [show conj 31 arowL.requires = conj 31 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 31 _ ha
  · rw [show conj 32 arowL.requires = conj 32 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 32 _ ha
  · rw [show conj 33 arowL.requires = conj 33 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 33 _ ha
  · rw [show conj 34 arowL.requires = conj 34 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 34 _ ha
  · rw [show conj 35 arowL.requires = conj 35 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 35 _ ha
  · rw [show conj 36 arowL.requires = conj 36 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 36 _ ha
  · rw [show conj 37 arowL.requires = conj 37 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 37 _ ha
  · rw [show conj 38 arowL.requires = conj 38 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 38 _ ha
  · rw [show conj 39 arowL.requires = conj 48 trowL.requires from rfl]
    exact T 48 (by decide)
  · rw [show conj 40 arowL.requires = conj 49 trowL.requires from rfl]
    exact T 49 (by decide)
  · rw [show conj 41 arowL.requires = conj 50 trowL.requires from rfl]
    exact T 50 (by decide)
  · rw [show conj 42 arowL.requires = conj 51 trowL.requires from rfl]
    exact T 51 (by decide)
  · rw [show conj 43 arowL.requires = conj 52 trowL.requires from rfl]
    exact T 52 (by decide)
  · rw [show conj 44 arowL.requires = conj 53 trowL.requires from rfl]
    exact T 53 (by decide)
  · rw [show conj 45 arowL.requires = conj 54 trowL.requires from rfl]
    exact T 54 (by decide)
  · rw [show conj 46 arowL.requires = conj 55 trowL.requires from rfl]
    exact T 55 (by decide)
  · rw [show conj 47 arowL.requires = conj 56 trowL.requires from rfl]
    exact T 56 (by decide)
  · rw [show conj 48 arowL.requires = conj 57 trowL.requires from rfl]
    exact T 57 (by decide)
  · rw [show conj 49 arowL.requires = conj 58 trowL.requires from rfl]
    exact T 58 (by decide)
  · rw [show conj 50 arowL.requires = conj 40 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 40 _ ha
  · rw [show conj 51 arowL.requires = conj 41 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 41 _ ha
  · rw [show conj 52 arowL.requires = conj 42 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 42 _ ha
  · rw [show conj 53 arowL.requires = conj 43 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 43 _ ha
  · rw [show conj 54 arowL.requires = conj 44 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 44 _ ha
  · rw [show conj 55 arowL.requires = conj 45 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 45 _ ha
  · rw [show conj 56 arowL.requires = conj 46 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 46 _ ha
  · rw [show conj 57 arowL.requires = conj 69 trowL.requires from rfl]
    exact T 69 (by decide)
  · rw [show conj 58 arowL.requires = conj 70 trowL.requires from rfl]
    exact T 70 (by decide)
  · rw [show conj 59 arowL.requires = conj 71 trowL.requires from rfl]
    exact T 71 (by decide)
  · rw [show conj 60 arowL.requires = conj 47 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 47 _ ha
  · rw [show conj 61 arowL.requires = conj 48 ApproxFramed.arow.requires from rfl]
    exact holds_conj _ _ _ 48 _ ha

end req

#verify_clean top_req_ofL
#verify_clean top_req_approxL

end FormalRV.Audit.Gidney2025Fixed.Lanes
