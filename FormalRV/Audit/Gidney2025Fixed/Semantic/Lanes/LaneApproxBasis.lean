import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxLab
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxBasis2

/-!
# The lane approximate row's writers at one member

The `assumes` writer `aInL` writes the lane label with a clean accumulator (`ain_basisL`), the
`ensures` writer `aOutL` the lane label with the accumulated residue (`aout_basisL`), as Gidney2025's
`ain_basis` and `aout_basis` read its writers, segment for segment.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ApproxFramed
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open OnePrimeFramed (mod3 e3D e3f2 e3f1 eM zs clr clr3 core pW)
open PrimesFramed (e3mb pctx pctx_values pval pval_ne pre PGeo)
open HoareTailRow (tailWidth)

section memberIn
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (L : ALay u) (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D")
  (ha : 2 ≤ u "W3a")
include hFL hu L hD hcl ha

/-- the `assumes` writer at an input member writes the lane label -/
theorem ain_basisL (x : Nat × Nat) (hz : x.1 < 2 ^ u "dim") :
    basisOf gDefs FL (actx c x) aInL (fun _ ↦ false) = labAL u x.1 x.2 0 0 := by
  set cx := actx c x with hcx
  have hw := actx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, aval_ne u x s hs]
  have G := L.G
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_dim; have := G.top_cb; have := G.recs; have := G.rec_top
  have := G.recTop_dim; have hmb := G.mb_f
  have := G.help_addr; have := G.addr_pp; have := G.pp_top; have := L.crec
  have vz : toN (SExpr.evalF gDefs FL cx (.var "z")) = x.1 := valN_toN (valN_var _ _ _ _ _ (hw _))
  have vy : toN (SExpr.evalF gDefs FL cx (.var "y")) = x.2 :=
    valN_toN (valN_var _ _ _ _ _ (hw _))
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs FL cx lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs FL cx ((SExpr.var "z").shr lo)) = x.1 / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "z")) hl)
  have eM' : SExpr.evalF gDefs FL cx eM = ((u "expBase" + u "m" : Nat) : ℂ) := by
    unfold eM; valn hvv, hw
  have e3D' : SExpr.evalF gDefs FL cx e3D = ((u "dlogBase" + 3 * (u "D" + 2) : Nat) : ℂ) := by
    unfold e3D; valn hvv, hw
  have e3f2' : SExpr.evalF gDefs FL cx e3f2 = ((u "accBase" + 3 * (u "f" + 2) : Nat) : ℂ) := by
    unfold e3f2; valn hvv, hw
  have e3mb' : SExpr.evalF gDefs FL cx e3mb = ((u "accBase" + 3 * u "maskBits" : Nat) : ℂ) := by
    unfold e3mb; valn hvv, hw
  have ecw := ecwa_in FL hFL c u hu hD hcl ha x
  have vr (s : String) (h : s ∉ ["z", "y"]) :
      SExpr.evalF gDefs FL cx (.var s) = (u s : ℂ) := valN_var _ _ _ _ _ (hvv s h)
  have lit (n : Nat) := evalF_lit_any gDefs FL cx n
  have e1 (a : SExpr) (k n : Nat) (h : SExpr.evalF gDefs FL cx a = (n : ℂ)) :
      SExpr.evalF gDefs FL cx (.add a (.lit k)) = ((n + k : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ h (lit k)
  have w1 := wires_range_q gDefs FL cx _ _ _ _ (lit 0) (vr "expBase" (by decide))
  have w2 := wires_range_q gDefs FL cx _ _ _ _ (vr "expBase" (by decide)) eM'
  have w3 := wires_range_q gDefs FL cx _ _ _ _ eM' (vr "dlogBase" (by decide))
  have w4 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (vr "dlogBase" (by decide)) e3D' (lit 3)
    (by decide)
  have w5 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ (vr "dlogBase" (by decide)))
    (e1 _ 1 _ e3D') (lit 3) (by decide)
  have w6 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 2 _ (vr "dlogBase" (by decide)))
    (e1 _ 2 _ e3D') (lit 3) (by decide)
  have w7 := wires_range_q gDefs FL cx _ _ _ _ e3D' (vr "accBase" (by decide))
  have w8 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (vr "accBase" (by decide)) e3f2' (lit 3)
    (by decide)
  have w9 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ (vr "accBase" (by decide)))
    (e1 _ 1 _ e3mb') (lit 3) (by decide)
  have w10 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ e3mb') (e1 _ 1 _ e3f2') (lit 3)
    (by decide)
  have w11 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 2 _ (vr "accBase" (by decide)))
    (e1 _ 2 _ e3f2') (lit 3) (by decide)
  have w12 := wires_range_q gDefs FL cx _ _ _ _ e3f2' (vr "resBase" (by decide))
  have w13 := wires_range_q gDefs FL cx _ _ _ _ (vr "resBase" (by decide))
    (vr "helpBase" (by decide))
  have w14 := wires_range_q gDefs FL cx _ _ _ _ (vr "helpBase" (by decide))
    (vr "addrBase" (by decide))
  have w15 := wires_range_q gDefs FL cx _ _ _ _ (vr "addrBase" (by decide))
    (vr "ppBase" (by decide))
  have w16 := wires_range_q gDefs FL cx _ _ _ _ (vr "ppBase" (by decide)) (vr "top" (by decide))
  have w17 := wires_range_q gDefs FL cx _ _ _ _ (vr "top" (by decide)) (vr "cb" (by decide))
  have w18 := wires_range_q gDefs FL cx _ _ _ _ (vr "cb" (by decide)) ecw
  have w19 := wires_range_q gDefs FL cx _ _ _ _ ecw (vr "recBase" (by decide))
  have w20 := wires_range_q gDefs FL cx _ _ _ _ (vr "recBase" (by decide))
    (vr "recTop" (by decide))
  have w21 := wires_range_q gDefs FL cx _ _ _ _ (vr "recTop" (by decide)) (vr "dim" (by decide))
  have n3 : ∀ a k, (a + 3 * (k + 2) + 1 - (a + 1) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n3' : ∀ a k, (a + 3 * (k + 2) + 2 - (a + 2) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n30 : ∀ a k, (a + 3 * (k + 2) - a + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n9 : (u "accBase" + 3 * u "maskBits" + 1 - (u "accBase" + 1) + 3 - 1) / 3 =
      u "maskBits" := by omega
  have n10 : (u "accBase" + 3 * (u "f" + 2) + 1 - (u "accBase" + 3 * u "maskBits" + 1) + 3 - 1) /
      3 = u "f" + 2 - u "maskBits" := by omega
  rw [n30] at w4 w8; rw [n3] at w5; rw [n3'] at w6 w11; rw [n9] at w9; rw [n10] at w10
  have hhigh : ∀ q, u "dim" ≤ q → x.1.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [aInL, zs, clr, clr3, basisOf]
  simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
    w19, w20, w21, vz, vy, vs _ _ eM', vs _ _ e3D', vs _ _ e3f2',
    vs _ _ (vr "top" (by decide)), vs _ _ ecw, vs _ _ (vr "recTop" (by decide))]
  simp only [labAL, inLane, labA, Nat.zero_testBit, ite_self]
  rcases Nat.lt_or_ge q (u "expBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "expBase" + u "m") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "dlogBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "dlogBase" + 3 * (u "D" + 2)) with h | h
  · rcases mod3 (q - u "dlogBase") with
      hm | hm | hm <;> pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "accBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "accBase" + 3 * (u "f" + 2)) with h | h
  · rcases Nat.lt_or_ge q (u "accBase" + 3 * u "maskBits") with h' | h' <;>
      rcases mod3 (q - u "accBase") with hm | hm | hm <;> pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "resBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "helpBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "addrBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "ppBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "top") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "cb") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "cb" + (u "P" * pW u + tailWidth u)) with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "recBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "recTop") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "dim") with h | h
  · pl_branch hhigh, hhigh, q
  pl_branch hhigh, hhigh, q

end memberIn

section memberOut
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : HoareDlogTables.Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hT : TB.At c) (L : ALay u) (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D")
  (ha : 2 ≤ u "W3a") (x : Nat × Nat × Nat)
include hFL hu hT L hD hcl ha

/-- the `ensures` writer at a member writes the lane label with the accumulated residue -/
theorem aout_basisL (hF : 2 * u "P" + u "W1" + u "w1" + u "w4" + 21 ≤ FL)
    (hz : x.1 < 2 ^ u "dim") :
    basisOf gDefs FL (pctx c x) aOutL (fun _ ↦ false) =
      labAL u x.1 x.2.1 0 ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc") := by
  have G := L.G
  set cx := pctx c x with hcx
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_dim; have := G.top_cb; have := G.recs; have := G.rec_top
  have := G.recTop_dim; have := G.help_addr; have := G.addr_pp; have := G.pp_top; have := L.crec
  have vz : toN (SExpr.evalF gDefs FL cx (.var "z")) = x.1 := valN_toN (valN_var _ _ _ _ _ (hw _))
  have vy : toN (SExpr.evalF gDefs FL cx (.var "y")) = x.2.1 :=
    valN_toN (valN_var _ _ _ _ _ (hw _))
  have ve : toN (SExpr.evalF gDefs FL cx
      (.mod (.add (.var "s") (.app "approxResidue" [.var "P", .var "y"])) (.var "trunc"))) =
      (x.2.2 + pre TB u (u "P") x.2.1) % u "trunc" := by
    obtain ⟨G', hG⟩ : ∃ G', FL = G' + 2 * u "P" + u "W1" + u "w1" + u "w4" + 21 :=
      ⟨FL - (2 * u "P" + u "W1" + u "w1" + u "w4" + 21), by omega⟩
    rw [hG]
    exact valN_toN (valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "s"))
      (HoareContributionValues.approxResidue_app_value (u "P") G' cx (.var "P") (.var "y")
        (u "P") (u "mx") (u "D") (u "w1") (u "W1") (u "W4") (u "w4") x.2.1 TB hT
        (u "modN") (u "shT") (hvv "modN" (by decide))
        (hvv "shT" (by decide)) (hvv "P" (by decide)) (hvv "mx" (by decide)) (hvv "D" (by decide))
        (hvv "w1" (by decide)) (hvv "W1" (by decide)) (hvv "W4" (by decide))
        (hvv "w4" (by decide)) (valN_var _ _ _ _ _ (hvv "P" (by decide)))
        (valN_var _ _ _ _ _ (hw "y"))))
      (valN_var _ _ _ _ _ (hvv "trunc" (by decide)))
      (lt_of_lt_of_le (Nat.two_pow_pos _) G.mb_trunc))
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs FL cx lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs FL cx ((SExpr.var "z").shr lo)) = x.1 / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "z")) hl)
  have eM' : SExpr.evalF gDefs FL cx eM = ((u "expBase" + u "m" : Nat) : ℂ) := by
    unfold eM; valn hvv, hw
  have e3D' : SExpr.evalF gDefs FL cx e3D = ((u "dlogBase" + 3 * (u "D" + 2) : Nat) : ℂ) := by
    unfold e3D; valn hvv, hw
  have e3f2' : SExpr.evalF gDefs FL cx e3f2 = ((u "accBase" + 3 * (u "f" + 2) : Nat) : ℂ) := by
    unfold e3f2; valn hvv, hw
  have e3f1' : SExpr.evalF gDefs FL cx e3f1 = ((u "accBase" + 3 * (u "f" + 1) : Nat) : ℂ) := by
    unfold e3f1; valn hvv, hw
  have ecw := ecwa_out FL hFL c u hu hD hcl ha x
  have vr (s : String) (h : s ∉ ["z", "y", "s"]) :
      SExpr.evalF gDefs FL cx (.var s) = (u s : ℂ) := valN_var _ _ _ _ _ (hvv s h)
  have lit (n : Nat) := evalF_lit_any gDefs FL cx n
  have e1 (a : SExpr) (k n : Nat) (h : SExpr.evalF gDefs FL cx a = (n : ℂ)) :
      SExpr.evalF gDefs FL cx (.add a (.lit k)) = ((n + k : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ h (lit k)
  have w1 := wires_range_q gDefs FL cx _ _ _ _ (lit 0) (vr "expBase" (by decide))
  have w2 := wires_range_q gDefs FL cx _ _ _ _ (vr "expBase" (by decide)) eM'
  have w3 := wires_range_q gDefs FL cx _ _ _ _ eM' (vr "dlogBase" (by decide))
  have w4 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (vr "dlogBase" (by decide)) e3D' (lit 3)
    (by decide)
  have w5 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ (vr "dlogBase" (by decide)))
    (e1 _ 1 _ e3D') (lit 3) (by decide)
  have w6 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 2 _ (vr "dlogBase" (by decide)))
    (e1 _ 2 _ e3D') (lit 3) (by decide)
  have w7 := wires_range_q gDefs FL cx _ _ _ _ e3D' (vr "accBase" (by decide))
  have w8 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (vr "accBase" (by decide)) e3f2' (lit 3)
    (by decide)
  have w9 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ (vr "accBase" (by decide)))
    (e1 _ 1 _ e3f1') (lit 3) (by decide)
  have w10 : Band.wires gDefs FL cx (.one .q (.add e3f1 (.lit 1))) =
      strideWires (u "accBase" + 3 * (u "f" + 1) + 1) 1 1 := by
    rw [wires_one_q gDefs FL cx _ _ (e1 _ 1 _ e3f1')]; simp [strideWires]
  have w11 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 2 _ (vr "accBase" (by decide)))
    (e1 _ 2 _ e3f2') (lit 3) (by decide)
  have w12 := wires_range_q gDefs FL cx _ _ _ _ e3f2' (vr "resBase" (by decide))
  have w13 := wires_range_q gDefs FL cx _ _ _ _ (vr "resBase" (by decide))
    (vr "helpBase" (by decide))
  have w14 := wires_range_q gDefs FL cx _ _ _ _ (vr "helpBase" (by decide))
    (vr "addrBase" (by decide))
  have w15 := wires_range_q gDefs FL cx _ _ _ _ (vr "addrBase" (by decide))
    (vr "ppBase" (by decide))
  have w16 := wires_range_q gDefs FL cx _ _ _ _ (vr "ppBase" (by decide)) (vr "top" (by decide))
  have w17 := wires_range_q gDefs FL cx _ _ _ _ (vr "top" (by decide)) (vr "cb" (by decide))
  have w19 := wires_range_q gDefs FL cx _ _ _ _ ecw (vr "recBase" (by decide))
  have w21 := wires_range_q gDefs FL cx _ _ _ _ (vr "recTop" (by decide)) (vr "dim" (by decide))
  have n3 : ∀ a k, (a + 3 * (k + 2) + 1 - (a + 1) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n3' : ∀ a k, (a + 3 * (k + 2) + 2 - (a + 2) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n30 : ∀ a k, (a + 3 * (k + 2) - a + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n31 : ∀ a k, (a + 3 * (k + 1) + 1 - (a + 1) + 3 - 1) / 3 = k + 1 := fun a k => by omega
  rw [n30] at w4 w8; rw [n3] at w5; rw [n3'] at w6 w11; rw [n31] at w9
  have hhigh : ∀ q, u "dim" ≤ q → x.1.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [aOutL, zs, clr, clr3, basisOf]
  simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w19,
    w21, vz, vy, ve, vs _ _ eM', vs _ _ e3D', vs _ _ e3f2', vs _ _ (vr "top" (by decide)),
    vs _ _ ecw, vs _ _ (vr "recTop" (by decide))]
  simp only [labAL, inLane, labA, Nat.zero_testBit, ite_self]
  rcases Nat.lt_or_ge q (u "expBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "expBase" + u "m") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "dlogBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "dlogBase" + 3 * (u "D" + 2)) with h | h
  · rcases mod3 (q - u "dlogBase") with
      hm | hm | hm <;> pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "accBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "accBase" + 3 * (u "f" + 2)) with h | h
  · rcases Nat.lt_or_ge q (u "accBase" + 3 * (u "f" + 1)) with h' | h' <;>
      rcases mod3 (q - u "accBase") with hm | hm | hm <;> pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "resBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "helpBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "addrBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "ppBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "top") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "cb") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "cb" + (u "P" * pW u + tailWidth u)) with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "recBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "recTop") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "dim") with h | h
  · pl_branch hhigh, hhigh, q
  pl_branch hhigh, hhigh, q


end memberOut

#verify_clean ain_basisL
#verify_clean aout_basisL

end FormalRV.Audit.Gidney2025Fixed.Lanes
