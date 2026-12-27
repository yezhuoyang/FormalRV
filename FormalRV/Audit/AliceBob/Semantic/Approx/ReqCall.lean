import FormalRV.Audit.AliceBob.Semantic.Approx.ReqNum

/-!
# The callees' requirements of `abApproxModexp` from its own

This module derives the `requires` of the callees of `abApproxModexp` from the row's own.
`ab_a_prow` gives the `requires` of the prime loop `abPrimes` (the row `Primes.abprow`) at the caller's
context: each of its clauses is a clause of the row (`abprow_conj_abarow`), and its record-width clause
follows from the row's through the approximate width. `ab_a_trow` gives the `requires` of the tail
`tailAfterPrimes`, a gadget of Gidney2025, at its call context `ct c u`, the record base after the
primes: `ab_via_free` and `ab_via_app` transport the tail clauses that are clauses of the row, and the
others follow from the row's scalar facts `ApproxNum u`.

It follows Gidney2025's `Composition/ApproxModexp/ApproxReq2` (`via_free`, `via_app`, `a_prow`,
`a_trow`), which read the `gApproxModexp` row. No clause of either callee is one of the two clauses in
which this row differs from that one, but for the prime loop's own two (`abprow`'s clauses 13 and 18,
this row's 15 and 20).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Approx

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.Audit.Gidney2025
open ApproxFramed (ct ct_values tv tv_ne tv_cb ag_ct)
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj pW)
open PrimesFramed (holds_of_conjs nconj holds_free okFree holds_agree envOK_loop cw_at)
open HoareTailRow (tailWidth)
open HoareDlogTables (Tables)
open FormalRV.Audit.AliceBob.Semantic.Primes (abprow abprow_nconj)

/-- a tail clause that is a call-free clause of the row -/
theorem ab_via_free (c : Ctx) (u : String → Nat) (FL : Nat)
    (hr : SProp'.holds gDefs FL c abarow.requires) (j n : Nat)
    (hj : conj j TailFramed.trow.requires = conj n abarow.requires)
    (hok : okFree ["cb"] (conj n abarow.requires) = true) :
    SProp'.holds gDefs FL (ct c u) (conj j TailFramed.trow.requires) := by
  rw [hj]
  exact (holds_free FL ["cb"] _ hok (ct c u) c (ag_ct c u)).mpr (holds_conj _ _ _ n _ hr)

/-- a tail clause that is a clause of the row reading no record base -/
theorem ab_via_app (c : Ctx) (u : String → Nat) (FL : Nat)
    (hr : SProp'.holds gDefs FL c abarow.requires) (j n : Nat)
    (hj : conj j TailFramed.trow.requires = conj n abarow.requires)
    (hok : OnePrimeFramed.Subst.okP gDefs ["cb"] [] [] (conj n abarow.requires) = true) :
    SProp'.holds gDefs FL (ct c u) (conj j TailFramed.trow.requires) := by
  rw [hj]
  exact (holds_agree ["cb"] envOK_loop FL _ hok (ct c u) c (ag_ct c u)).mpr
    (holds_conj _ _ _ n _ hr)

section req
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abarow.requires)
include hFL hu hr

/-- the prime loop's `requires` at the caller's context, from the row's -/
theorem ab_a_prow : SProp'.holds gDefs FL c abprow.requires := by
  have N := ab_approx_num FL hFL c u hu hr
  have h38 := N.crec
  have VC (s : String) := valN_var gDefs FL c s (u s) (hu s)
  refine holds_of_conjs _ _ _ _ (fun j hj ↦ ?_)
  rw [abprow_nconj] at hj
  by_cases hj38 : j = 38
  · subst hj38
    rw [abprow_conj38]
    exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (VC "cb")
      (cw_at FL (by omega) c u hu N.D2 N.clD N.W3a2 (.var "P") (u "P")
        (valN_var _ _ _ _ _ (hu "P")))) (VC "recBase") (by omega)
  · rw [abprow_conj_abarow j hj hj38]
    exact holds_conj _ _ _ _ _ hr

/-- the tail's `requires` at its call context, from the row's -/
theorem ab_a_trow (TT : Tables) (hT : TT.At c) (hF : 2 * u "P" + u "W1" + u "w1" + 10 ≤ FL) :
    SProp'.holds gDefs FL (ct c u) TailFramed.trow.requires := by
  have N := ab_approx_num FL hFL c u hu hr
  have p4 := N.D2; have p3 := N.w1two; have p38 := N.crec; have p39 := N.rec_top
  have p37 := N.top_cb; have p33 := N.pp_top1; have p36 := N.top_dim; have p26 := N.dlog_acc
  have p27 := N.acc_res; have p28 := N.res_help; have p29 := N.help_addr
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
    exact holds_lt _ _ _ _ _ _ _ (HoareDlogAfter.dlogAfter_app_value (u "P") G
      ((ct c u).withVar "y" (k : ℂ)) (.var "P")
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
  · exact ab_via_free c u FL hr 2 4 rfl (by decide)
  · exact ab_via_free c u FL hr 3 2 rfl (by decide)
  · exact ab_via_free c u FL hr 4 6 rfl (by decide)
  · exact ab_via_free c u FL hr 5 7 rfl (by decide)
  · exact ab_via_free c u FL hr 6 25 rfl (by decide)
  · exact t7
  · exact ab_via_free c u FL hr 8 31 rfl (by decide)
  · exact t9
  · exact t10
  · exact ab_via_free c u FL hr 11 33 rfl (by decide)
  · exact t12
  · exact ab_via_free c u FL hr 13 40 rfl (by decide)
  · exact ab_via_free c u FL hr 14 8 rfl (by decide)
  · exact ab_via_app c u FL hr 15 46 rfl (by decide)
  · exact t16
  · exact ab_via_app c u FL hr 17 43 rfl (by decide)

end req

#verify_clean ab_a_prow
#verify_clean ab_a_trow

end FormalRV.Audit.AliceBob.Semantic.Approx
