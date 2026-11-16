import FormalRV.Audit.AliceBob.Semantic.Approx.ReqRow
import FormalRV.Audit.AliceBob.Semantic.Success.TopClauses

/-!
# What the top row's `requires` gives the approximate modexp

This module derives, from the `requires` of the row `alicebob` (`abtrow`), the `requires` of the call
`abApproxModexp(top)`, as Gidney2025's `Composition/Top/TopReq` does from the `requires` of
`gidney2025`. The numeric layout `TopNum u` and the facts on the two readout widths are read off the
same `requires` in `Success/TopClauses` (`ab_top_num`, `ab_analytic_top`).

* `ab_top_trunc`: the bounds on the truncation (`TopTrunc u`), which the layout of the approximate
  modexp reads and `TopNum` does not carry: clauses 11, 12, 59 and 60, through `Success/TopClauses`
  (`ab_mask_fits`, `ab_mtrunc_pos`, `ab_trunc_eq`).
* `ab_top_req_approx`: the `requires` of `abApproxModexp` (the row `Approx.abarow`) at its call context
  `cA c u`, which binds the callee's record base to `top`. Clauses 15 and 20 of the callee are the top
  row's clauses 6 and 9 verbatim (`abarow_conj15_top`, `abarow_conj20_top`); 40 clauses are clauses the
  top row shares with Gidney2025's (`via_abtop`, through that module's table `aSrc`); the other seven
  follow from the layout.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Top

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.TopFramed
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj pW)
open PrimesFramed (holds_of_conjs nconj holds_agree envOK_loop mt_at)
open ApproxFramed (arow cwa_value)
open HoareTailRow (tailWidth)
open FormalRV.Audit.AliceBob.Semantic.Approx (abarow abarow_nconj abarow_conj)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num ab_mask_fits ab_mtrunc_pos ab_trunc_eq)

/-! ### The truncation -/

/-- the bounds on the truncation that the approximate modexp's layout reads -/
structure TopTrunc (u : String → Nat) : Prop where
  mbTrunc : 2 ^ u "maskBits" ≤ u "trunc"
  truncF : u "trunc" ≤ 2 ^ u "f"
  mPos : 1 ≤ u "modN" / 2 ^ u "shT"
  truncM : u "trunc" = u "modN" / 2 ^ u "shT"

section num
variable (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (hr : SProp'.holds gDefs FL c abtrow.requires)
include hu hr

/-- the bounds on the truncation, from this row's `requires` -/
theorem ab_top_trunc (hFL : 1 ≤ FL) : TopTrunc u := by
  obtain ⟨G, rfl⟩ : ∃ G, FL = G + 1 := ⟨FL - 1, by omega⟩
  obtain ⟨-, hmb, hf⟩ := ab_mask_fits (G + 1) c u hu hr hFL
  exact ⟨hmb, hf, ab_mtrunc_pos G c u hu hr, ab_trunc_eq G c u hu hr⟩

end num

/-! ### The approximate modexp's `requires` at its call -/

/-- clause 15 of the `abApproxModexp` row is the top row's clause 6: `W3a*w3 ≤ cl + 1` -/
theorem abarow_conj15_top : conj 15 abarow.requires = conj 6 abtrow.requires := rfl

/-- clause 20 of the `abApproxModexp` row is the top row's clause 9: `ell ≤ W4*w4` -/
theorem abarow_conj20_top : conj 20 abarow.requires = conj 9 abtrow.requires := rfl

/-- every caller clause that Gidney2025's table `aSrc` names is one of the top row's 65 -/
theorem aSrc_lt : ∀ p ∈ aSrc, p.2 < 65 := by decide

/-- a clause of `gApproxModexp`'s `requires` that is a clause the two top rows share holds at
the call context -/
theorem via_abtop (c : Ctx) (u : String → Nat) (FL : Nat)
    (hr : SProp'.holds gDefs FL c abtrow.requires) (p : Nat × Nat) (hp : p ∈ aSrc)
    (h6 : p.2 ≠ 6) (h9 : p.2 ≠ 9) :
    SProp'.holds gDefs FL (cA c u) (conj p.1 arow.requires) := by
  rw [aSrc_eq p hp]
  exact (holds_agree ["cb"] envOK_loop FL _ (aSrc_ok p hp) (cA c u) c (ag_cA c u)).mpr
    (abtrow_clause FL c p.2 (aSrc_lt p hp) h6 h9 hr)

/-- the `abApproxModexp` requirement at its call context, from the top requirement -/
theorem ab_top_req_approx (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c abtrow.requires) :
    SProp'.holds gDefs FL (cA c u) abarow.requires := by
  have N := ab_top_num FL c u hu hr
  have X := ab_top_trunc FL c u hu hr (by omega)
  have hw := cA_values c u hu
  have V (s : String) (hs : s ≠ "cb") :
      SExpr.evalF gDefs FL (cA c u) (.var s) = (u s : ℂ) := by
    rw [evalF_var_any, hw, uA_ne u s hs]
  have Vcb : SExpr.evalF gDefs FL (cA c u) (.var "cb") = (u "top" : ℂ) := by
    rw [evalF_var_any, hw, uA_cb]
  have L (n : Nat) := evalF_lit_any gDefs FL (cA c u) n
  -- a clause of the top row that reads no record base holds at the call context
  have A (i : Nat)
      (hok : OnePrimeFramed.Subst.okP gDefs ["cb"] [] [] (conj i abtrow.requires) = true) :
      SProp'.holds gDefs FL (cA c u) (conj i abtrow.requires) :=
    (holds_agree ["cb"] envOK_loop FL _ hok (cA c u) c (ag_cA c u)).mpr (holds_conj _ _ _ i _ hr)
  apply holds_of_conjs
  rw [abarow_nconj]
  intro j hj
  by_cases h15 : j = 15
  · subst h15
    rw [abarow_conj15_top]
    exact A 6 (by decide)
  by_cases h20 : j = 20
  · subst h20
    rw [abarow_conj20_top]
    exact A 9 (by decide)
  rw [abarow_conj j hj h15 h20]
  have T (i : Nat) (h : (j, i) ∈ aSrc) (hi : i ≠ 6 ∧ i ≠ 9) :=
    via_abtop c u FL hr (j, i) h hi.1 hi.2
  interval_cases j
  · exact T 13 (by decide) (by decide)
  · exact T 14 (by decide) (by decide)
  · have hW : 0 < u "W1" := by
      rcases Nat.eq_zero_or_pos (u "W1") with h | h
      · have h1 := N.mW
        rw [h, zero_mul] at h1
        have := N.mxy; have := N.mx1
        omega
      · exact h
    exact holds_lt _ _ _ _ _ _ _ (L 0) (V "W1" (by decide)) hW
  · exact T 19 (by decide) (by decide)
  · exact holds_le _ _ _ _ _ _ _ (L 2) (V "D" (by decide)) (by have := N.cl2; have := N.clD; omega)
  · exact T 24 (by decide) (by decide)
  · exact T 3 (by decide) (by decide)
  · exact T 4 (by decide) (by decide)
  · exact T 28 (by decide) (by decide)
  · exact T 0 (by decide) (by decide)
  · exact T 1 (by decide) (by decide)
  · exact T 2 (by decide) (by decide)
  · exact holds_le _ _ _ _ _ _ _ (V "mx" (by decide)) (V "m" (by decide))
      (by have := N.mxy; omega)
  · exact T 10 (by decide) (by decide)
  · exact T 5 (by decide) (by decide)
  · exact absurd rfl h15
  · exact T 7 (by decide) (by decide)
  · exact T 8 (by decide) (by decide)
  · exact T 21 (by decide) (by decide)
  · exact T 23 (by decide) (by decide)
  · exact absurd rfl h20
  · exact T 22 (by decide) (by decide)
  · exact holds_lt _ _ _ _ _ _ _ (L 0) (V "w3" (by decide)) (by have := N.w3; omega)
  · exact T 11 (by decide) (by decide)
  · exact T 12 (by decide) (by decide)
  · exact T 35 (by decide) (by decide)
  · exact T 36 (by decide) (by decide)
  · exact T 37 (by decide) (by decide)
  · exact T 38 (by decide) (by decide)
  · exact T 39 (by decide) (by decide)
  · exact T 41 (by decide) (by decide)
  · exact T 40 (by decide) (by decide)
  · exact T 42 (by decide) (by decide)
  · exact T 43 (by decide) (by decide)
  · exact T 44 (by decide) (by decide)
  · exact T 45 (by decide) (by decide)
  · exact T 31 (by decide) (by decide)
  · exact holds_le _ _ _ _ _ _ _ (V "top" (by decide)) Vcb le_rfl
  · obtain ⟨G, rfl⟩ : ∃ G, FL = G + 2 := ⟨FL - 2, by omega⟩
    have hcw := cwa_value G (cA c u) (uA u) hw (.var "P") (u "P")
      (valN_var _ _ _ _ _ (by rw [hw, uA_ne u "P" (by decide)]))
      (by rw [uA_ne u "D" (by decide)]; have := N.cl2; have := N.clD; omega)
      (by rw [uA_ne u "D" (by decide), uA_ne u "cl" (by decide)]; exact N.clD)
      (by rw [uA_ne u "W3a" (by decide)]; exact N.W3a2)
    rw [pW_uA, tailWidth_uA] at hcw
    exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ Vcb hcw) (V "recBase" (by decide))
      (by have := N.recs; have := N.cbv; omega)
  · exact T 48 (by decide) (by decide)
  · exact T 49 (by decide) (by decide)
  · exact T 25 (by decide) (by decide)
  · exact T 26 (by decide) (by decide)
  · exact T 27 (by decide) (by decide)
  · exact T 54 (by decide) (by decide)
  · exact T 57 (by decide) (by decide)
  · exact T 58 (by decide) (by decide)
  · exact T 59 (by decide) (by decide)
  · exact holds_le _ _ _ _ _ _ _
      (mt_at FL (by omega) (cA c u) u (by rw [hw, uA_ne u "modN" (by decide)])
        (by rw [hw, uA_ne u "shT" (by decide)]))
      (V "trunc" (by decide)) (le_of_eq X.truncM.symm)

#verify_clean ab_top_trunc
#verify_clean ab_top_req_approx

end FormalRV.Audit.AliceBob.Semantic.Top
