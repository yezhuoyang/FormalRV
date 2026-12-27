import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneReq

/-!
# Each lane's one-prime requirement at its rest valuation

At trip `t`, lane `k`'s rest runs Gidney2025's one-prime calls at the lane valuation `vr k t`: the
lane's registers, the prime `i = k*Lp + t`, its rest slot as `cb`, and the third loop's band. Read
there, every clause of `gOnePrime`'s `requires` holds (`lane_req`): a per-prime clause is
`gPrimesL`'s at prime `i`, a global clause is `gPrimesL`'s own, and a layout clause is the lane
layout (`vr_num`).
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
open OnePrimeFramed (conj holds_conj oprow cwE pW rs OPNum OPGeo)
open OnePrimeFramed.Subst (Ag)
open PrimesFramed (body nconj nconj_op holds_of_conjs holds_agree okFree holds_free cw_at mt_at)
open HoareLoop4LawNumeric (bind_values)
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)

namespace Concrete

/-- lane `k`'s rest context at trip `t`: the caller's, with the nine names its valuation binds -/
def cL (c : Ctx) (u : String → Nat) (k t : Nat) : Ctx :=
  ((((((((c.withVar "dlogBase" ((lanes u).dl k : ℂ)).withVar "resBase" ((rest u).re k : ℂ)).withVar
    "helpBase" ((rest u).hb k : ℂ)).withVar "addrBase" ((lanes u).ad k : ℂ)).withVar "ppBase"
    ((lanes u).pp k : ℂ)).withVar "i" ((k * (rest u).Lp + t : Nat) : ℂ)).withVar "cb"
    ((rest u).sl k t : ℂ)).withVar "recBase" ((rest u).rb3 : ℂ)).withVar "recTop"
    (((rest u).rb3 + (k * (rest u).Lp + t + 1) * rs u : Nat) : ℂ)

theorem cL_values (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (k t : Nat) :
    ∀ s, (cL c u k t).lookupVar s = ((lanes u).vr (rest u) k t s : ℂ) :=
  bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values _ _
    (bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values c u hu "dlogBase" _)
    "resBase" _) "helpBase" _) "addrBase" _) "ppBase" _) "i" _) "cb" _) "recBase" _) "recTop" _

/-- the names a lane's valuation binds, and those but the prime -/
def S9 : List String :=
  ["dlogBase", "resBase", "helpBase", "addrBase", "ppBase", "i", "cb", "recBase", "recTop"]
def S8 : List String :=
  ["dlogBase", "resBase", "helpBase", "addrBase", "ppBase", "cb", "recBase", "recTop"]

theorem ag9 (c : Ctx) (u : String → Nat) (k t : Nat) : Ag S9 (cL c u k t) c := by
  refine ⟨fun s hs ↦ ?_, rfl, rfl⟩
  simp only [S9, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  simp only [cL, lookupVar_withVar, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h3),
    ite_eq_right (Ne.symm h4), ite_eq_right (Ne.symm h5), ite_eq_right (Ne.symm h6), ite_eq_right (Ne.symm h7),
    ite_eq_right (Ne.symm h8), ite_eq_right (Ne.symm h9)]

theorem ag8 (c : Ctx) (u : String → Nat) (k t : Nat) :
    Ag S8 (cL c u k t) (c.withVar "i" ((k * (u "P" / u "K") + t : Nat) : ℂ)) := by
  refine ⟨fun s hs ↦ ?_, rfl, rfl⟩
  simp only [S8, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  obtain ⟨h1, h2, h3, h4, h5, h7, h8, h9⟩ := hs
  simp only [cL, lookupVar_withVar, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h3),
    ite_eq_right (Ne.symm h4), ite_eq_right (Ne.symm h5), ite_eq_right (Ne.symm h7), ite_eq_right (Ne.symm h8),
    ite_eq_right (Ne.symm h9)]
  rfl

theorem envOK8 : OnePrimeFramed.Subst.envOK gDefs S8 = true := by decide

/-! ### Which caller clause each callee clause is -/

theorem nconj_L : nconj prowL.requires = 61 := rfl

abbrev B51 : SProp' := body (conj 51 prowL.requires)
abbrev B52 : SProp' := body (conj 52 prowL.requires)
abbrev B55 : SProp' := body (conj 55 prowL.requires)

theorem c51 : conj 51 prowL.requires = .allLt "i" (.var "P") B51 := rfl
theorem c52 : conj 52 prowL.requires = .allLt "i" (.var "P") B52 := rfl
theorem c55 : conj 55 prowL.requires = .allLt "i" (.var "P") B55 := rfl

/-- the callee clauses read at a prime of the caller's per-prime clauses -/
def loopSrcL : List (Nat × SProp') :=
  [(0, conj 0 B51), (1, conj 1 B51), (2, conj 2 B51), (3, conj 3 B51), (4, conj 4 B51),
    (27, conj 5 B51), (28, conj 6 B51), (29, conj 7 B51), (30, B52),
    (50, conj 0 B55), (51, conj 1 B55), (52, conj 2 B55), (53, conj 3 B55), (54, conj 4 B55),
    (55, conj 5 B55)]

/-- the callee clauses that are the caller's global clauses -/
def globSrc : List (Nat × Nat) :=
  [(5, 7), (6, 8), (7, 11), (8, 12), (9, 13), (10, 14), (12, 0), (13, 1), (14, 2), (15, 4),
    (16, 5), (17, 6), (18, 10), (19, 16), (20, 17), (21, 18), (22, 19), (23, 20), (26, 24),
    (42, 46)]

theorem loopSrcL_eq : ∀ p ∈ loopSrcL, conj p.1 oprow.requires = p.2 := by
  intro p hp
  simp only [loopSrcL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem globSrc_eq : ∀ p ∈ globSrc, conj p.1 oprow.requires = conj p.2 prowL.requires := by
  intro p hp
  simp only [globSrc, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> rfl

theorem loopSrcL_ok : ∀ p ∈ loopSrcL, OnePrimeFramed.Subst.okP gDefs S8 [] [] p.2 = true := by
  decide

theorem globSrc_ok : ∀ p ∈ globSrc, okFree S9 (conj p.2 prowL.requires) = true := by
  decide

section req
variable (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hr : SProp'.holds gDefs FL c prowL.requires)

/-- a callee clause that is a per-prime clause of the caller -/
theorem via_loopL (k t : Nat) (P Q : SProp') (hj : P = Q)
    (hok : OnePrimeFramed.Subst.okP gDefs S8 [] [] Q = true)
    (hQ : SProp'.holds gDefs FL (c.withVar "i" ((k * (u "P" / u "K") + t : Nat) : ℂ)) Q) :
    SProp'.holds gDefs FL (cL c u k t) P := by
  rw [hj]
  exact (holds_agree S8 envOK8 FL Q hok (cL c u k t) _ (ag8 c u k t)).mpr hQ

include hr in
/-- a callee clause that is a global clause of the caller -/
theorem via_globL (k t j n : Nat) (hj : conj j oprow.requires = conj n prowL.requires)
    (hok : okFree S9 (conj n prowL.requires) = true) :
    SProp'.holds gDefs FL (cL c u k t) (conj j oprow.requires) := by
  rw [hj]
  exact (holds_free FL S9 _ hok (cL c u k t) c (ag9 c u k t)).mpr (holds_conj _ _ _ n _ hr)

include hFL hu hr in
/-- lane `k`'s one-prime requirement at its rest valuation at trip `t` -/
theorem lane_req (k t : Nat) (hk : k < u "K") (ht : t < u "P" / u "K") :
    SProp'.holds gDefs FL (cL c u k t) oprow.requires := by
  have LF := lane_facts FL hFL c u hu hr
  have N := vr_num LF k t hk ht
  have G := N.geo
  have hw := cL_values c u hu k t
  set v := (lanes u).vr (rest u) k t with hv
  have H (n : Nat) := holds_conj _ _ _ n _ hr
  have VC (s : String) (f : Nat) := valN_var gDefs f c s (u s) (hu s)
  have V (s : String) (f : Nat) := valN_var gDefs f (cL c u k t) s (v s) (hw s)
  have hne (s : String) (h : s ∉ S9) : v s = u s := LaneSys.vr_ne _ _ _ _ _ h
  have hMt : u "modN" / 2 ^ u "shT" ≤ u "trunc" := le_of_holds _ _ _ _ _ _ _
    (mt_at FL hFL c u (hu "modN") (hu "shT")) (VC "trunc" FL) (H 60)
  have hM : 1 ≤ u "modN" / 2 ^ u "shT" := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1)
    (mt_at FL hFL c u (hu "modN") (hu "shT")) (H 59)
  have hmt := mt_at FL hFL (cL c u k t) v (hw "modN") (hw "shT")
  rw [hne "modN" (by decide), hne "shT" (by decide)] at hmt
  have hpW : pW v = pW u := LaneSys.pW_vr _ _ _ _
  have cwv (K : SExpr) (n : Nat) (hK : SExpr.evalF gDefs (FL - 1) (cL c u k t) K = (n : ℂ)) :
      SExpr.evalF gDefs FL (cL c u k t) (cwE K) = ((n * pW u : Nat) : ℂ) := by
    rw [← hpW]; exact cw_at FL hFL (cL c u k t) v hw N.D2 G.clD N.W3a2 K n hK
  have hi : v "i" = k * (u "P" / u "K") + t := LaneSys.vr_i _ _ _ _
  have hcb : v "cb" = (rest u).sl k t := LaneSys.vr_cb _ _ _ _
  have hiP := G.i_lt
  have := LF.top_cb; have := LF.cb_rec
  have hiW : v "i" * pW u ≤ u "P" * pW u := Nat.mul_le_mul_right _ hiP.le
  have hPv : v "P" = u "P" := hne "P" (by decide)
  have htop : v "top" = u "top" := hne "top" (by decide)
  have hsl : u "recBase" ≤ (rest u).sl k t := by show u "recBase" ≤ u "recBase" + _ + _; omega
  have hband := OnePrimeFramed.one_prime_band v G
  rw [hpW] at hband
  have hrecs := G.recs_fit
  rw [hpW] at hrecs
  have hrbt := G.rb_top
  unfold OnePrimeFramed.rb OnePrimeFramed.rs at hrbt
  refine holds_of_conjs _ _ _ _ (fun j hj ↦ ?_)
  rw [nconj_op] at hj
  have hkP' : k * (u "P" / u "K") + t < toN (SExpr.evalF gDefs FL c (.var "P")) := by
    rw [valN_toN (VC "P" FL)]; rw [← hi, ← hPv]; exact hiP
  have hB51 : SProp'.holds gDefs FL (c.withVar "i" ((k * (u "P" / u "K") + t : Nat) : ℂ)) B51 := by
    have h := H 51; rw [c51] at h; exact h _ hkP'
  have hB52 : SProp'.holds gDefs FL (c.withVar "i" ((k * (u "P" / u "K") + t : Nat) : ℂ)) B52 := by
    have h := H 52; rw [c52] at h; exact h _ hkP'
  have hB55 : SProp'.holds gDefs FL (c.withVar "i" ((k * (u "P" / u "K") + t : Nat) : ℂ)) B55 := by
    have h := H 55; rw [c55] at h; exact h _ hkP'
  interval_cases j
  · exact via_loopL FL c u k t _ (conj 0 B51) rfl (by decide) (holds_conj _ _ _ 0 _ hB51)
  · exact via_loopL FL c u k t _ (conj 1 B51) rfl (by decide) (holds_conj _ _ _ 1 _ hB51)
  · exact via_loopL FL c u k t _ (conj 2 B51) rfl (by decide) (holds_conj _ _ _ 2 _ hB51)
  · exact via_loopL FL c u k t _ (conj 3 B51) rfl (by decide) (holds_conj _ _ _ 3 _ hB51)
  · exact via_loopL FL c u k t _ (conj 4 B51) rfl (by decide) (holds_conj _ _ _ 4 _ hB51)
  · exact via_globL FL c u hr k t 5 7 rfl (by decide)
  · exact via_globL FL c u hr k t 6 8 rfl (by decide)
  · exact via_globL FL c u hr k t 7 11 rfl (by decide)
  · exact via_globL FL c u hr k t 8 12 rfl (by decide)
  · exact via_globL FL c u hr k t 9 13 rfl (by decide)
  · exact via_globL FL c u hr k t 10 14 rfl (by decide)
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) N.resW
  · exact via_globL FL c u hr k t 12 0 rfl (by decide)
  · exact via_globL FL c u hr k t 13 1 rfl (by decide)
  · exact via_globL FL c u hr k t 14 2 rfl (by decide)
  · exact via_globL FL c u hr k t 15 4 rfl (by decide)
  · exact via_globL FL c u hr k t 16 5 rfl (by decide)
  · exact via_globL FL c u hr k t 17 6 rfl (by decide)
  · exact via_globL FL c u hr k t 18 10 rfl (by decide)
  · exact via_globL FL c u hr k t 19 16 rfl (by decide)
  · exact via_globL FL c u hr k t 20 17 rfl (by decide)
  · exact via_globL FL c u hr k t 21 18 rfl (by decide)
  · exact via_globL FL c u hr k t 22 19 rfl (by decide)
  · exact via_globL FL c u hr k t 23 20 rfl (by decide)
  · exact holds_lt _ _ _ _ _ _ _ (V "i" FL) (V "P" FL) hiP
  · exact holds_le _ _ _ _ _ _ _ hmt (by rw [← hne "trunc" (by decide)] at *; exact V "trunc" FL)
      hMt
  · exact via_globL FL c u hr k t 26 24 rfl (by decide)
  · exact via_loopL FL c u k t _ (conj 5 B51) rfl (by decide) (holds_conj _ _ _ 5 _ hB51)
  · exact via_loopL FL c u k t _ (conj 6 B51) rfl (by decide) (holds_conj _ _ _ 6 _ hB51)
  · exact via_loopL FL c u k t _ (conj 7 B51) rfl (by decide) (holds_conj _ _ _ 7 _ hB51)
  · exact via_loopL FL c u k t _ B52 rfl (by decide) hB52
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) G.exp_dlog
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) G.dlog_acc
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) G.acc_res
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) G.res_help
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) G.help_addr
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) N.addr_pp3
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) N.addr_pp1
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) N.addr_pp4
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) N.pp_top1
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) N.pp_top3
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) N.pp_top4
  · exact via_globL FL c u hr k t 42 46 rfl (by decide)
  · exact holds_le _ _ _ _ _ _ _ (V "top" FL) (V "cb" FL) G.top_cb
  · exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "cb" FL) (cwv _ 1 (evalF_lit_any _ _ _ _)))
      (V "recBase" FL) (by omega)
  · exact holds_le _ _ _ _ _ _ _ (V "top" FL) (valN_sub _ _ _ _ _ _ _ (V "cb" FL)
      (evalF_mul_nat _ _ _ _ _ _ _ (V "i" FL) (cwv _ 1 (evalF_lit_any _ _ _ _)))
      (by rw [Nat.one_mul, hcb]; omega)) (by rw [Nat.one_mul, hcb, htop]; omega)
  · exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (V "cb" FL)
      (cwv _ (v "P" - v "i") (valN_sub _ _ _ _ _ _ _ (V "P" _) (V "i" _) hiP.le)))
      (V "recBase" FL) hrecs
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw; all_goals exact N.W3a2) (V "recTop" FL)
      (by rw [Nat.succ_mul]; omega)
  · exact holds_le _ _ _ _ _ _ _ (V "recTop" FL) (V "dim" FL) G.recTop_dim
  · exact holds_le _ _ _ _ _ _ _ (by valn hw, hw) (by valn hw, hw) N.res_pad
  · exact via_loopL FL c u k t _ (conj 0 B55) rfl (by decide) (holds_conj _ _ _ 0 _ hB55)
  · exact via_loopL FL c u k t _ (conj 1 B55) rfl (by decide) (holds_conj _ _ _ 1 _ hB55)
  · exact via_loopL FL c u k t _ (conj 2 B55) rfl (by decide) (holds_conj _ _ _ 2 _ hB55)
  · exact via_loopL FL c u k t _ (conj 3 B55) rfl (by decide) (holds_conj _ _ _ 3 _ hB55)
  · exact via_loopL FL c u k t _ (conj 4 B55) rfl (by decide) (holds_conj _ _ _ 4 _ hB55)
  · exact via_loopL FL c u k t _ (conj 5 B55) rfl (by decide) (holds_conj _ _ _ 5 _ hB55)
  · exact holds_le _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1) hmt hM

end req

end Concrete

#verify_clean Concrete.lane_req

end FormalRV.Audit.Gidney2025Fixed.Lanes
