import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsSign

/-!
# Rounds row's parsed assumes and ensures as finite superpositions

This module reads the rounds row's parsed `assumes` and `ensures` as finite superpositions over the members
`(z, dlog)`: the labels are `rsIn`/`rsOut` (`rs_in_basis`, `rs_out_basis`), the `ensures` coefficient carries
`(-1)^(l3Phase + popCountBelow)` (`rs_sign_value`); the `assumes` names every wire (`rs_in_rest`) and the
`ensures` leaves the rounds' record region unnamed (`rs_out_region`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth widthE addrBand carryBand flagBand rail0Band rail1Band)
open HoareUnloop3StepLowering (flag)
open HoareLoop4LawNumeric (bind_values)
open HoareLookupWriters (clearBand)
open HoareUnloop3RoundsCells (withU2)

/-! ### The rounds' bands -/

section bands
variable (F : Nat) (ck : Ctx) (v : String → Nat) (hw : ∀ s, ck.lookupVar s = (v s : ℂ))
  (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb")
include hw ha htop0

theorem allE_value (fl : Nat) : SExpr.evalF l3Defs fl ck allE = ((allW v : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "W3a"))
    (evalF_lit_any _ _ _ 2) ha) (bw2E_value fl ck v hw)

theorem cbFsE_value (fl : Nat) :
    SExpr.evalF l3Defs fl ck cbFsE = ((cbFN (withU2 v 0) : Nat) : ℂ) := by
  have e : cbFN (withU2 v 0) = v "cb" - CWFN v - HoareUnloop3RecordSource.fourthWidth v := by
    show v "cb" - 0 * (2 * v "W3b" * bandWidth v) - CWFN v - HoareUnloop3RecordSource.fourthWidth v = _
    rw [Nat.zero_mul, Nat.sub_zero]
  rw [e]
  exact valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "cb"))
    (cwfE_value fl ck v hw ha) (by omega)) (l4wE_value fl ck v hw) (by omega)

/-- Every band of the rounds' `assumes` and `ensures`, at fuel `F + 1`. -/
theorem rs_bands :
    (Band.range .q (.lit 0) (.var "dim")).wires l3Defs (F + 1) ck = strideWires 0 1 (v "dim") ∧
    (Band.range .q (.lit 0) (.var "cb")).wires l3Defs (F + 1) ck = strideWires 0 1 (v "cb") ∧
    (Band.range .q ((SExpr.var "cb").add allE) (.var "dim")).wires l3Defs (F + 1) ck =
      strideWires (v "cb" + allW v) 1 (v "dim" - (v "cb" + allW v)) ∧
    dlogFullBand.wires l3Defs (F + 1) ck = strideWires (v "dlogBase" + 1) 3 (v "W3a" * v "w3") ∧
    resWBand.wires l3Defs (F + 1) ck = strideWires (v "resBase" + 1) 3 (RWn v) ∧
    addrBand.wires l3Defs (F + 1) ck = strideWires (v "addrBase") 1 (2 * v "w3") ∧
    HoareLoop3StepWriters.productBand.wires l3Defs (F + 1) ck = strideWires (v "ppBase") 1 (2 ^ (2 * v "w3")) ∧
    rail0Band.wires l3Defs (F + 1) ck = strideWires (v "helpBase") 3 (v "ell" + 1) ∧
    rail1Band.wires l3Defs (F + 1) ck = strideWires (v "helpBase" + 1) 3 (v "ell" + 1) ∧
    carryBand.wires l3Defs (F + 1) ck = strideWires (v "helpBase" + 2) 3 (v "ell" + 1) ∧
    flagBand.wires l3Defs (F + 1) ck = [flag v] ∧
    roundsBand.wires l3Defs (F + 1) ck = strideWires (v "cb") 1 (allW v) ∧
    slotBand.wires l3Defs (F + 1) ck = [slotA v] ∧
    recMapSBand.wires l3Defs (F + 1) ck = recWires (withU2 v 0) := by
  have vv (fl : Nat) (s : String) := valN_var l3Defs fl ck s (v s) (hw s)
  have lit (fl n : Nat) := evalF_lit_any l3Defs fl ck n
  have hp2 := valN_pow l3Defs (F + 1) ck _ _ 2 (2 * v "w3") (lit _ 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 2) (vv _ "w3"))
  have strided (lo hi : SExpr) (a n : Nat) (hlo : SExpr.evalF l3Defs (F + 1) ck lo = (a : ℂ))
      (hhi : SExpr.evalF l3Defs (F + 1) ck hi = ((a + 3 * n : Nat) : ℂ)) :
      (Band.strided .q lo hi (.lit 3)).wires l3Defs (F + 1) ck = strideWires a 3 n := by
    rw [wires_strided_q _ _ _ _ _ _ a (a + 3 * n) 3 hlo hhi (lit _ 3) (by decide),
      show a + 3 * n - a + 3 - 1 = 3 * n + 3 - 1 by omega, stride_cells _ _ (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using! wires_range_q l3Defs (F + 1) ck _ _ 0 (v "dim") (lit _ 0) (vv _ "dim")
  · simpa using! wires_range_q l3Defs (F + 1) ck _ _ 0 (v "cb") (lit _ 0) (vv _ "cb")
  · exact wires_range_q l3Defs (F + 1) ck _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "cb")
      (allE_value ck v hw ha htop0 _)) (vv _ "dim")
  · apply strided _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "dlogBase") (lit _ 1))
    rw [show v "dlogBase" + 1 + 3 * (v "W3a" * v "w3") =
      v "dlogBase" + 3 * (v "W3a" * v "w3") + 1 by ring]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv _ "W3a") (vv _ "w3"))))
      (lit _ 1)
  · have hrw : SExpr.evalF l3Defs (F + 1) ck resWE = ((RWn v : Nat) : ℂ) := by
      have := l3ResW_app_value F ck (.var "W3b") (.var "w3") (.var "ell") (v "W3b") (v "w3")
        (v "ell") (vv _ "W3b") (vv _ "w3") (vv _ "ell")
      unfold resWE; rw [this]; rfl
    apply strided _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "resBase") (lit _ 1))
    rw [show v "resBase" + 1 + 3 * RWn v = v "resBase" + 3 * RWn v + 1 by ring]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 3) hrw)) (lit _ 1)
  · simpa using! wires_range_q l3Defs (F + 1) ck _ _ _ (v "addrBase" + 2 * v "w3")
      (vv _ "addrBase") (evalF_add_nat _ _ _ _ _ _ _ (vv _ "addrBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 2) (vv _ "w3")))
  · simpa using! wires_range_q l3Defs (F + 1) ck _ _ _ (v "ppBase" + 2 ^ (2 * v "w3"))
      (vv _ "ppBase") (evalF_add_nat _ _ _ _ _ _ _ (vv _ "ppBase") hp2)
  · exact strided _ _ _ _ (vv _ "helpBase") (evalF_add_nat _ _ _ _ _ _ _ (vv _ "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 3) (evalF_add_nat _ _ _ _ _ _ _ (vv _ "ell") (lit _ 1))))
  · apply strided _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "helpBase") (lit _ 1))
    rw [show v "helpBase" + 1 + 3 * (v "ell" + 1) = v "helpBase" + 3 * (v "ell" + 1) + 1 by ring]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 3) (evalF_add_nat _ _ _ _ _ _ _ (vv _ "ell") (lit _ 1))))
      (lit _ 1)
  · apply strided _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "helpBase") (lit _ 2))
    rw [show v "helpBase" + 2 + 3 * (v "ell" + 1) = v "helpBase" + 3 * (v "ell" + 1) + 2 by ring]
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 3) (evalF_add_nat _ _ _ _ _ _ _ (vv _ "ell") (lit _ 1))))
      (lit _ 2)
  · exact wires_one_q _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (vv _ "helpBase") (evalF_mul_nat _ _ _ _ _ _ _ (lit _ 3) (evalF_add_nat _ _ _ _ _ _ _ (vv _ "ell")
        (lit _ 1)))) (lit _ 2))
  · have := wires_range_q l3Defs (F + 1) ck _ _ _ _ (vv _ "cb")
      (evalF_add_nat _ _ _ _ _ _ _ (vv _ "cb") (allE_value ck v hw ha htop0 _))
    rw [show v "cb" + allW v - v "cb" = allW v by omega] at this
    exact this
  · exact wires_one_q _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "recBase") (evalF_mul_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (vv _ "W3a") (lit _ 2) ha) (vv _ "W3b")))
  · unfold recMapSBand recWires
    simp only [Band.wires]
    have hn : SExpr.evalF l3Defs (F + 1) ck recNE = ((recNN v : Nat) : ℂ) :=
      evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv _ "W3a") (lit _ 2) ha)
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv _ "W3b") (vv _ "ell")) (lit _ 1))
    rw [valN_toN hn]
    have hsp : ((Space.q == Space.c) = false) := by decide
    simp only [hsp, Bool.false_eq_true, ite_false, zero_add]
    apply List.map_congr_left
    intro t _
    dsimp only
    have hwt := bind_values ck v hw "t" t
    have vt (s : String) (hs : s ≠ "t") (fl : Nat) :
        SExpr.evalF l3Defs fl (ck.withVar "t" (t : ℂ)) (.var s) = (v s : ℂ) := by
      apply valN_var
      simpa [Symbolic.Env.update, hs] using! hwt s
    have hcf : SExpr.evalF l3Defs F (ck.withVar "t" (t : ℂ)) cbFsE =
        ((cbFN (withU2 v 0) : Nat) : ℂ) := by
      have := cbFsE_value (ck.withVar "t" (t : ℂ)) (Symbolic.Env.update v "t" t) hwt
        (by simpa [Symbolic.Env.update] using! ha)
        (by simpa [Symbolic.Env.update, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN] using! htop0) F
      rw [this]
      simp [cbFN, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN, bandWidth, Symbolic.Env.update, withU2]
    have hp := l3RecPos_app_value F (ck.withVar "t" (t : ℂ)) (.var "t") (.var "w3") (.var "W3a")
      (.var "W3b") (.var "ell") (.var "recBase") cbFsE t (v "w3") (v "W3a") (v "W3b") (v "ell")
      (v "recBase") (cbFN (withU2 v 0))
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
      (vt "w3" (by decide) _) (vt "W3a" (by decide) _) (vt "W3b" (by decide) _)
      (vt "ell" (by decide) _) (vt "recBase" (by decide) _) hcf ha
    unfold recPosSE
    rw [hp, toN_natCast]
    rfl

end bands

#verify_clean rs_bands

/-! ### The labels at the member values -/

section vals
variable (T : Tables) (v : String → Nat) (p : Nat × Nat)

theorem recPosW0_vals : recPosW (withU2 (valsR v p) 0) = recPosW (withU2 v 0) := by
  funext t
  simp [recPosW, recPosN, cbFN, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN, bandWidth, valsR, Symbolic.Env.update, withU2]

theorem recWires0_vals : recWires (withU2 (valsR v p) 0) = recWires (withU2 v 0) := by
  unfold recWires
  rw [recPosW0_vals]
  simp [recNN, valsR, Symbolic.Env.update, withU2]

theorem rsIn_vals : rsIn T (valsR v p) = rsIn T v := by
  funext z d
  unfold rsIn
  rw [recWires0_vals]
  simp [rsInIn, RWn, valsR, Symbolic.Env.update, slotA, flag, bandWidth, allW]

theorem rsOut_vals : rsOut T (valsR v p) = rsOut T v := by
  funext z d
  unfold rsOut
  rw [recWires0_vals]
  simp [rsOutIn, RWn, valsR, Symbolic.Env.update, slotA, flag, bandWidth, allW]

end vals

/-- Writing bits keeps a pointwise agreement. -/
theorem writeBits_pt (L : List Nat) (x : Nat) (f f' : BasisFn) (q : Nat) (h : f q = f' q) :
    writeBits L x f q = writeBits L x f' q := by
  unfold writeBits
  generalize L.zipIdx = M
  induction M generalizing f f' with
  | nil => exact h
  | cons a M ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [setAt]
    split_ifs
    · rfl
    · exact h

/-- With no rounds the `assumes` and `ensures` labels agree. -/
theorem rsIn_eq_rsOut (T : Tables) (v : String → Nat) (hn : v "W3a" - 2 = 0) (z d q : Nat)
    (hq : q < v "dim") : rsIn T v z d q = rsOut T v z d q := by
  unfold rsIn rsOut
  apply writeBits_pt
  have h0 : allW v = 0 := by unfold allW; rw [hn, Nat.zero_mul]
  rw [rsInIn_ite, rsOutIn_ite, h0, hn, ite_eq_right (by omega : ¬ (v "cb" ≤ q ∧ q < v "cb" + 0))]
  have e : (if v "cb" + 0 ≤ q ∧ q < v "cb" + 0 + (v "dim" - (v "cb" + 0)) then
      (z >>> (v "cb" + 0)).testBit (q - (v "cb" + 0))
      else if 0 ≤ q ∧ q < 0 + v "cb" then z.testBit (q - 0) else false) =
      (if 0 ≤ q ∧ q < 0 + v "dim" then z.testBit (q - 0) else false) := by
    by_cases hi : v "cb" ≤ q
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.testBit_shiftRight]
      congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
  rw [e]

/-! ### The parsed kets -/

section parse
variable (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb")
  (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr (v "i"))
  (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3"))
  (hF : 2 * v "W3a" + 2 * v "W3b" + 30 ≤ F)
include hv ha htop0 hT hp1 hcap hF

theorem rs_vals_facts (p : Nat × Nat) :
    (∀ s, (ctxR c p).lookupVar s = (valsR v p s : ℂ)) ∧ 2 ≤ valsR v p "W3a" ∧
    CWFN (valsR v p) + HoareUnloop3RecordSource.fourthWidth (valsR v p) ≤ valsR v p "cb" := by
  refine ⟨ctxR_values c v hv p, ?_, ?_⟩
  · rw [valsR_ne v p "W3a" (by decide) (by decide)]; exact ha
  · have e1 : CWFN (valsR v p) = CWFN v := by simp [CWFN, lkN, owN, swN, valsR, Symbolic.Env.update]
    have e2 : HoareUnloop3RecordSource.fourthWidth (valsR v p) = HoareUnloop3RecordSource.fourthWidth v := by simp [HoareUnloop3RecordSource.fourthWidth, valsR, Symbolic.Env.update]
    rw [e1, e2, valsR_ne v p "cb" (by decide) (by decide)]
    exact htop0

theorem rs_in_basis (p : Nat × Nat) :
    basisOf l3Defs (F + 1) (ctxR c p) rsInW (fun _ ↦ false) = rsIn T v p.1 p.2 := by
  obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨b0, -, -, bd, br, ba, bp, b0r, b1r, b2r, bf, bb, bs, brec⟩ :=
    rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
  have vv (fl : Nat) (s : String) := valN_var l3Defs fl (ctxR c p) s _ (hw s)
  have hold : SExpr.evalF l3Defs (F + 1) (ctxR c p) (oldAppE ((SExpr.var "W3a").sub (.lit 2))) =
      ((oldN T (valsR v p "w3") (valsR v p "i") (valsR v p "dlog") (valsR v p "W3a" - 2) : Nat) :
        ℂ) := by
    have hcap' : T.pr (valsR v p "i") ≤ 2 ^ (valsR v p "W3b" * valsR v p "w3") := by
      simpa [valsR, Symbolic.Env.update] using! hcap
    have hp1' : 1 < T.pr (valsR v p "i") := by simpa [valsR, Symbolic.Env.update] using! hp1
    apply l3Old_value_ge _ (F + 1) _ _ _ _ _ _ _ _ _ _
      (by rw [valsR_ne v p "W3a" (by decide) (by decide),
        valsR_ne v p "W3b" (by decide) (by decide)]; omega)
      (valN_sub _ _ _ _ _ _ _ (vv _ "W3a") (evalF_lit_any _ _ _ 2) ha') (vv _ "w3") (vv _ "W3b")
      (vv _ "i") (vv _ "dlog") T hT hp1' hcap'
  rw [← rsIn_vals T v p]
  simp only [rsInW, basisOf, evalF_var_any, hw, toN_natCast, b0, bd, br, bb, brec, ba, bp, b0r,
    b1r, b2r, bf, bs, hold, rsIn, rsInIn, clearBand]
  simp [valsR, Symbolic.Env.update]

theorem rs_out_basis (p : Nat × Nat) :
    basisOf l3Defs (F + 1) (ctxR c p) rsOutW (fun _ ↦ false) = rsOut T v p.1 p.2 := by
  obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨-, bl, bhi, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs, brec⟩ :=
    rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
  have vv (fl : Nat) (s : String) := valN_var l3Defs fl (ctxR c p) s _ (hw s)
  have hold : SExpr.evalF l3Defs (F + 1) (ctxR c p) (oldAppE (.lit 0)) =
      ((oldN T (valsR v p "w3") (valsR v p "i") (valsR v p "dlog") 0 : Nat) : ℂ) := by
    have hcap' : T.pr (valsR v p "i") ≤ 2 ^ (valsR v p "W3b" * valsR v p "w3") := by
      simpa [valsR, Symbolic.Env.update] using! hcap
    have hp1' : 1 < T.pr (valsR v p "i") := by simpa [valsR, Symbolic.Env.update] using! hp1
    apply l3Old_value_ge _ (F + 1) _ _ _ _ _ _ _ _ _ _
      (by rw [valsR_ne v p "W3b" (by decide) (by decide)]; omega)
      (evalF_lit_any _ _ _ 0) (vv _ "w3") (vv _ "W3b") (vv _ "i") (vv _ "dlog") T hT hp1'
      hcap'
  have hz := valN_shr l3Defs (F + 1) (ctxR c p) (.var "z") ((SExpr.var "cb").add allE) _ _
    (vv _ "z") (evalF_add_nat _ _ _ _ _ _ _ (vv _ "cb") (allE_value _ _ hw ha' ht' _))
  rw [← rsOut_vals T v p]
  simp only [rsOutW, basisOf, evalF_var_any, hw, toN_natCast, bl, bhi, bd, br, brec, ba, bp, b0r,
    b1r, b2r, bf, bs, hold, valN_toN hz, Nat.shiftRight_eq_div_pow, rsOut, rsOutIn, clearBand]
  simp [valsR, Symbolic.Env.update]

theorem rs_sign_value (p : Nat × Nat) :
    SExpr.evalF l3Defs (F + 1) (ctxR c p) rsSignE = sgnS T v p.2 := by
  have vs (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") (fl : Nat) :
      SExpr.evalF l3Defs fl (ctxR c p) (.var s) = (v s : ℂ) :=
    valN_var _ _ _ _ _ (by rw [ctxR_values c v hv p s, valsR_ne v p s h1 h2])
  have vd (fl : Nat) : SExpr.evalF l3Defs fl (ctxR c p) (.var "dlog") = (p.2 : ℂ) := by
    apply valN_var; simp [ctxR, Ctx.withVar, Ctx.lookupVar]
  have hph := l3Phase_value F (ctxR c p) (.var "rec") (.var "w3") (.var "W3a") (.var "W3b")
    (.var "ell") (.var "i") (.var "dlog") (v "rec") (v "w3") (v "W3a") (v "W3b") (v "ell")
    (v "i") p.2 (by omega) ha (vs "rec" (by decide) (by decide) _)
    (vs "w3" (by decide) (by decide) _) (vs "W3a" (by decide) (by decide) _)
    (vs "W3b" (by decide) (by decide) _) (vs "ell" (by decide) (by decide) _)
    (vs "i" (by decide) (by decide) _) (vd _) T hT hp1 hcap
  have hpc := popCount_value (F - 1) (ctxR c p) (((SExpr.var "W3a").sub (.lit 2)).mul
    (.var "W3b")) (.var "rec") ((v "W3a" - 2) * v "W3b") (v "rec")
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vs "W3a" (by decide) (by decide) _)
      (evalF_lit_any _ _ _ 2) ha) (vs "W3b" (by decide) (by decide) _))
    (vs "rec" (by decide) (by decide) _)
  rw [show F - 1 + 2 = F + 1 by omega] at hpc
  have hP : SExpr.evalF l3Defs (F + 1) (ctxR c p) rsPhaseE =
      (((List.range (v "W3a" - 2)).foldl (fun acc u ↦ acc +
          phaseN T (v "w3") (v "W3a") (v "W3b") (v "ell") (v "i") (v "rec") p.2 u) 0 +
        (List.range ((v "W3a" - 2) * v "W3b")).foldl (fun acc t ↦ acc + bitN (v "rec") t) 0 :
          Nat) : ℂ) := evalF_add_nat _ _ _ _ _ _ _ hph hpc
  rw [rsSignE, evalF_pow_any, evalF_neg_any, evalF_lit_any, hP, toI_natCast, zpow_natCast]
  unfold sgnS
  norm_num

theorem rs_in_vector :
    Ket.toVec l3Defs (F + 1) c (v "dim") rsInKet = ∑ p ∈ S0R v,
      c.lookupAmp "α" (p.1 + 2 ^ v "dim" * p.2) • f_to_vec (v "dim") (rsIn T v p.1 p.2) := by
  rw [rsInKet, rd_fam_vector _ c v hv _ _ rfl]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [rd_amp _ c v hv p, rs_in_basis F c v hv ha htop0 T hT hp1 hcap hF p]

theorem rs_out_vector :
    Ket.toVec l3Defs (F + 1) c (v "dim") rsOutKet = ∑ p ∈ S0R v,
      (c.lookupAmp "α" (p.1 + 2 ^ v "dim" * p.2) * sgnS T v p.2) •
        f_to_vec (v "dim") (rsOut T v p.1 p.2) := by
  rw [rsOutKet, rd_fam_vector _ c v hv _ _ rfl]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  rw [evalF_mul_any, rd_amp _ c v hv p, rs_sign_value F c v hv ha htop0 T hT hp1 hcap hF p,
    rs_out_basis F c v hv ha htop0 T hT hp1 hcap hF p]

theorem rs_in_rest : restWires (v "dim") (Ket.wires l3Defs (F + 1) c rsInKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
  rw [rsInKet, rd_fam_mem (F + 1) c v hv _ rsInW q True (fun p _ ↦ ?_)]
  · trivial
  obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨b0, -⟩ := rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
  simp only [rsInW, Writer.wires, List.mem_append, iff_true]
  iterate 11 left
  rw [b0, mem_stride1, valsR_ne v p "dim" (by decide) (by decide)]
  omega

/-- The rounds' record region is left unnamed by the `ensures`. -/
theorem rs_out_region (g0 : RdGeo (HoareUnloop3RoundsLowering.trip v 0))
    (hreg : v "cb" + allW v ≤ v "recBase") (q : Nat) (hlo : v "cb" ≤ q)
    (hhi : q < v "cb" + allW v) :
    q ∈ restWires (v "dim") (Ket.wires l3Defs (F + 1) c rsOutKet) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21⟩ := trip_all v 0 g0
  have hRW := RWn_ge v
  unfold restWires
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp only [decide_eq_true_eq]
  rw [rsOutKet, rd_fam_mem (F + 1) c v hv _ rsOutW q False (fun p _ ↦ ?_)]
  · exact id
  obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p
  obtain ⟨-, bl, bhi, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs, brec⟩ :=
    rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
  have e (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") := valsR_ne v p s h1 h2
  have eRW : RWn (valsR v p) = RWn v := by simp [RWn, valsR, Symbolic.Env.update]
  have eAW : allW (valsR v p) = allW v := by simp [allW, bandWidth, valsR, Symbolic.Env.update]
  have eFl : flag (valsR v p) = flag v := by simp [flag, valsR, Symbolic.Env.update]
  have eSl : slotA (valsR v p) = slotA v := by simp [slotA, valsR, Symbolic.Env.update]
  simp only [rsOutW, Writer.wires, List.mem_append, bl, bhi, bd, br, brec, ba, bp, b0r, b1r, b2r,
    bf, bs, eRW, eAW, eFl, eSl, recWires0_vals, e "cb" (by decide) (by decide),
    e "dim" (by decide) (by decide), e "W3b" (by decide) (by decide),
    e "dlogBase" (by decide) (by decide), e "W3a" (by decide) (by decide),
    e "w3" (by decide) (by decide), e "resBase" (by decide) (by decide),
    e "addrBase" (by decide) (by decide), e "ppBase" (by decide) (by decide),
    e "helpBase" (by decide) (by decide), e "ell" (by decide) (by decide),
    mem_stride1, mem_strideWires, List.mem_singleton, iff_false]
  rintro (((((((((((h | h) | ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h) | h) | ⟨i, hi, h⟩) |
    ⟨i, hi, h⟩) | ⟨i, hi, h⟩) | h) | h) | h)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    have := rec_where v 0 g0 t (List.mem_range.mp ht)
    omega

end parse

#verify_clean rs_in_basis
#verify_clean rs_out_basis
#verify_clean rs_sign_value
#verify_clean rs_in_vector
#verify_clean rs_out_vector
#verify_clean rs_in_rest
#verify_clean rs_out_region
#verify_clean rsIn_eq_rsOut

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
