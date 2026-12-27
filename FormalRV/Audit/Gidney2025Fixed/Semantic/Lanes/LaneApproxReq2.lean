import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxScatter

/-!
# The lane approximate row's `requires` at its callees

The tail's `requires` at its call context from `gApproxModexpL`'s (`a_trowL`), and the caller's
facts the transports use (`a_factsL`), as Gidney2025's `a_trow` and `a_facts` read `gApproxModexp`'s.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ApproxFramed
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj pW)
open PrimesFramed (holds_of_conjs nconj holds_free okFree holds_agree envOK_loop cw_at)
open HoareTailRow (tailWidth)
open HoareDlogTables (Tables)

/-- a tail clause that is a call-free clause of the caller -/
theorem via_freeL (c : Ctx) (u : String → Nat) (FL : Nat)
    (hr : SProp'.holds gDefs FL c arowL.requires) (j n : Nat)
    (hj : conj j TailFramed.trow.requires = conj n arowL.requires)
    (hok : okFree ["cb"] (conj n arowL.requires) = true) :
    SProp'.holds gDefs FL (ct c u) (conj j TailFramed.trow.requires) := by
  rw [hj]
  exact (holds_free FL ["cb"] _ hok (ct c u) c (ag_ct c u)).mpr (holds_conj _ _ _ n _ hr)

/-- a tail clause that is a clause of the caller reading no record base -/
theorem via_appL (c : Ctx) (u : String → Nat) (FL : Nat)
    (hr : SProp'.holds gDefs FL c arowL.requires) (j n : Nat)
    (hj : conj j TailFramed.trow.requires = conj n arowL.requires)
    (hok : OnePrimeFramed.Subst.okP gDefs ["cb"] [] [] (conj n arowL.requires) = true) :
    SProp'.holds gDefs FL (ct c u) (conj j TailFramed.trow.requires) := by
  rw [hj]
  exact (holds_agree ["cb"] envOK_loop FL _ hok (ct c u) c (ag_ct c u)).mpr
    (holds_conj _ _ _ n _ hr)

section req
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c arowL.requires)
include hFL hu hr

/-- the caller's facts the transports use -/
theorem a_factsL :
    2 ≤ u "D" ∧ u "cl" ≤ u "D" ∧ 2 ≤ u "W3a" ∧ 2 ≤ u "w1" ∧
      u "cb" + (u "P" * pW u + tailWidth u) ≤ u "recBase" ∧
      u "recBase" + u "P" * ((u "W3a" - 2) * u "W3b" + 2) ≤ u "recTop" ∧
      u "top" ≤ u "cb" ∧ u "ppBase" + 2 ^ u "w1" ≤ u "top" ∧ u "top" ≤ u "dim" ∧
      u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase" ∧ u "accBase" + 3 * (u "f" + 2) ≤ u "resBase" ∧
      u "resBase" + 3 * (u "ell" + 2) ≤ u "helpBase" ∧
      u "helpBase" + 3 * (u "ell" + 2) ≤ u "addrBase" := by
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  have L (n : Nat) := evalF_lit_any gDefs FL c n
  have M3 (s : String) (n : Nat) :=
    evalF_mul_nat _ _ _ _ _ _ _ (L 3) (evalF_add_nat _ _ _ _ _ _ _ (VC s) (L n))
  have p4 : 2 ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "D") (holds_conj _ _ _ 4 _ hr)
  have p10 : u "cl" ≤ u "D" := le_of_holds _ _ _ _ _ _ _ (VC "cl") (VC "D")
    (holds_conj _ _ _ 10 _ hr)
  have p13 : 2 ≤ u "W3a" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "W3a") (holds_conj _ _ _ 13 _ hr)
  have p3 : 2 ≤ u "w1" := le_of_holds _ _ _ _ _ _ _ (L 2) (VC "w1") (holds_conj _ _ _ 3 _ hr)
  obtain ⟨G, rfl⟩ : ∃ G, FL = G + 2 := ⟨FL - 2, by omega⟩
  refine ⟨p4, p10, p13, p3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "cb")
      (cwa_value G c u hu (.var "P") (u "P") (valN_var _ _ _ _ _ (hu "P")) p4 p10 p13))
      (VC "recBase") (holds_conj _ _ _ 38 _ hr)
  · have LF := lane_facts (G + 2) (by omega) c u hu (a_prowL (G + 2) (by omega) c u hu hr)
    have := LF.rb3_top
    have : u "recBase" ≤ Concrete.rb3 u := by unfold Concrete.rb3; omega
    show u "recBase" + u "P" * OnePrimeFramed.rs u ≤ u "recTop"
    omega
  · exact le_of_holds _ _ _ _ _ _ _ (VC "top") (VC "cb") (holds_conj _ _ _ 37 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "ppBase")
      (valN_pow _ _ _ _ _ _ _ (L 2) (VC "w1"))) (VC "top") (holds_conj _ _ _ 33 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (VC "top") (VC "dim") (holds_conj _ _ _ 36 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "dlogBase") (M3 "D" 2))
      (VC "accBase") (holds_conj _ _ _ 26 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "accBase") (M3 "f" 2))
      (VC "resBase") (holds_conj _ _ _ 27 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "resBase") (M3 "ell" 2))
      (VC "helpBase") (holds_conj _ _ _ 28 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "helpBase") (M3 "ell" 2))
      (VC "addrBase") (holds_conj _ _ _ 29 _ hr)

/-- the tail's `requires` at its call context, from the row's -/
theorem a_trowL (TT : Tables) (hT : TT.At c) (hF : 2 * u "P" + u "W1" + u "w1" + 10 ≤ FL) :
    SProp'.holds gDefs FL (ct c u) TailFramed.trow.requires := by
  obtain ⟨p4, p10, p13, p3, p38, p39, p37, p33, p36, p26, p27, p28, p29⟩ :=
    a_factsL FL hFL c u hu hr
  have hw := ct_values c u hu
  have V (s : String) (hs : s ≠ "cb") (f : Nat) :
      SExpr.evalF gDefs f (ct c u) (.var s) = (u s : ℂ) := by
    rw [← tv_ne u s hs]; exact valN_var _ _ _ _ _ (hw s)
  have Vcb (f : Nat) : SExpr.evalF gDefs f (ct c u) (.var "cb") =
      ((u "cb" + u "P" * pW u : Nat) : ℂ) := by
    rw [← tv_cb u]; exact valN_var _ _ _ _ _ (hw "cb")
  have L (n : Nat) := evalF_lit_any gDefs FL (ct c u) n
  have h1 : u "w1" < 2 ^ u "w1" := Nat.lt_two_pow_self
  have h2 : u "w1" / 2 < 2 ^ (u "w1" / 2) := Nat.lt_two_pow_self
  have h3 : u "w1" - u "w1" / 2 < 2 ^ (u "w1" - u "w1" / 2) := Nat.lt_two_pow_self
  have hsplit : u "w1" / 2 ≤ u "w1" := Nat.div_le_self _ _
  have vw1 := V "w1" (by decide) FL
  have vh := valN_fdiv gDefs FL (ct c u) (.var "w1") (.lit 2) (u "w1") 2 vw1 (L 2) (by omega)
  have t0 : SProp'.holds gDefs FL (ct c u) (conj 0 TailFramed.trow.requires) :=
    holds_lt _ _ _ _ _ _ _ (L 0) vh (by omega)
  have t1 : SProp'.holds gDefs FL (ct c u) (conj 1 TailFramed.trow.requires) :=
    holds_lt _ _ _ _ _ _ _ (L 0) (valN_sub _ _ _ _ _ _ _ vw1 vh hsplit) (by omega)
  have t7 : SProp'.holds gDefs FL (ct c u) (conj 7 TailFramed.trow.requires) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "dlogBase" (by decide) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (L 3) (V "D" (by decide) _))) (V "addrBase" (by decide) _)
      (by omega)
  have t9 : SProp'.holds gDefs FL (ct c u) (conj 9 TailFramed.trow.requires) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "ppBase" (by decide) _)
      (valN_pow _ _ _ _ _ _ _ (L 2) vw1)) (V "dim" (by decide) _) (by omega)
  have T1 : SExpr.evalF gDefs FL (ct c u) (.mul (.var "W1") (.sub (.add (.sub (.pow (.lit 2)
      (.var "w1")) (.var "w1")) (.mul (.lit 2) (.var "D"))) (.lit 2))) =
      ((u "W1" * HoareLoop1LookupContract.recordStride u : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (V "W1" (by decide) _) (valN_sub _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (L 2) vw1) vw1 h1.le)
        (evalF_mul_nat _ _ _ _ _ _ _ (L 2) (V "D" (by decide) _))) (L 2) (by omega))
  have T2 : SExpr.evalF gDefs FL (ct c u) (.mul (.var "W1") (.sub (.sub (.add (.pow (.lit 2)
      (.fdiv (.var "w1") (.lit 2))) (.pow (.lit 2) (.sub (.var "w1") (.fdiv (.var "w1")
        (.lit 2))))) (.var "w1")) (.lit 2))) =
      ((u "W1" * HoareTailRow.relStride u : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (V "W1" (by decide) _) (valN_sub _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (L 2) vh)
        (valN_pow _ _ _ _ _ _ _ (L 2) (valN_sub _ _ _ _ _ _ _ vw1 vh hsplit)))
        vw1 (by omega)) (L 2) (by omega))
  have htw : tailWidth u = u "W1" * HoareLoop1LookupContract.recordStride u + u "D" +
      u "W1" * HoareTailRow.relStride u := rfl
  have t10 : SProp'.holds gDefs FL (ct c u) (conj 10 TailFramed.trow.requires) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (Vcb _) T1) (V "D" (by decide) _)) T2) (V "recTop" (by decide) _)
      (by omega)
  have t12 : SProp'.holds gDefs FL (ct c u) (conj 12 TailFramed.trow.requires) :=
    holds_le _ _ _ _ _ _ _ (V "top" (by decide) _) (Vcb _) (by omega)
  have t16 : SProp'.holds gDefs FL (ct c u) (conj 16 TailFramed.trow.requires) := by
    show ∀ k : ℕ, _ → _
    intro k _
    have hk : ((ct c u).withVar "y" (k : ℂ)).lookupVar "y" = (k : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hky (s : String) (hs : s ≠ "y") (hs' : s ≠ "cb") :
        ((ct c u).withVar "y" (k : ℂ)).lookupVar s = (u s : ℂ) := by
      rw [lookupVar_withVar, ite_eq_right (Ne.symm hs), hw, tv_ne u s hs']
    obtain ⟨G, hG⟩ : ∃ G, FL = G + 2 * u "P" + u "W1" + u "w1" + 10 :=
      ⟨FL - (2 * u "P" + u "W1" + u "w1" + 10), by omega⟩
    rw [hG]
    exact holds_lt _ _ _ _ _ _ _ (HoareDlogAfter.dlogAfter_app_value (u "P") G ((ct c u).withVar "y" (k : ℂ)) (.var "P")
      (.var "y") (u "P") (u "mx") (u "D") (u "w1") (u "W1") k TT hT
      (hky "P" (by decide) (by decide))
      (hky "mx" (by decide) (by decide)) (hky "D" (by decide) (by decide))
      (hky "w1" (by decide) (by decide)) (hky "W1" (by decide) (by decide))
      (valN_var _ _ _ _ _ (hky "P" (by decide) (by decide))) (valN_var _ _ _ _ _ hk))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _
        (hky "D" (by decide) (by decide)))) (Nat.mod_lt _ (Nat.two_pow_pos _))
  refine holds_of_conjs _ _ _ _ (fun j hj ↦ ?_)
  rw [show nconj TailFramed.trow.requires = 18 from rfl] at hj
  interval_cases j
  · exact t0
  · exact t1
  · exact via_freeL c u FL hr 2 4 rfl (by decide)
  · exact via_freeL c u FL hr 3 2 rfl (by decide)
  · exact via_freeL c u FL hr 4 6 rfl (by decide)
  · exact via_freeL c u FL hr 5 7 rfl (by decide)
  · exact via_freeL c u FL hr 6 25 rfl (by decide)
  · exact t7
  · exact via_freeL c u FL hr 8 31 rfl (by decide)
  · exact t9
  · exact t10
  · exact via_freeL c u FL hr 11 33 rfl (by decide)
  · exact t12
  · exact via_freeL c u FL hr 13 50 rfl (by decide)
  · exact via_freeL c u FL hr 14 8 rfl (by decide)
  · exact via_appL c u FL hr 15 56 rfl (by decide)
  · exact t16
  · exact via_appL c u FL hr 17 53 rfl (by decide)

end req

#verify_clean a_factsL
#verify_clean a_trowL

end FormalRV.Audit.Gidney2025Fixed.Lanes
