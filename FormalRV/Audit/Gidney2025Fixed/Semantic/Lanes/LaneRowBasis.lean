import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRowLab

/-!
# The prime loop's row writers at one member

At a member `(z, y, s)` of the lane prime loop's family, the `assumes` writer `pInL` writes the row
label `labL` with a clean main dlog register and the accumulator word `s` (`in_basisL`), and the
`ensures` writer `pOutL` writes it with the last dlog word and the accumulated residue
(`out_basisL`), as Gidney2025's `in_basis` and `out_basis` read `gPrimes`'s writers, segment for
segment.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open ResourceProof (gDefs)
open OnePrimeFramed (mod3 e3D e3f2 e3f1 eM zs clr clr3 core cwE pW dAf)

namespace Concrete

section member
variable (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (L : LaneFacts u) (x : Nat × Nat × Nat)
include hFL hu L

/-- the `assumes` writer at a member writes the row label with a clean main dlog register -/
theorem in_basisL (hz : x.1 < 2 ^ u "dim") (hs : x.2.2 < 2 ^ u "maskBits") :
    basisOf gDefs FL (pctx c x) pInL (fun _ ↦ false) = labL u x.1 x.2.1 0 x.2.2 := by
  have hD := L.D2; have hcl := L.clD; have ha := L.W3a2
  set cx := pctx c x with hcx
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := L.exp_dlog; have := L.dlog_acc; have := L.dstride; have := L.acc_buf; have := L.buf_res
  have := L.res_help; have := L.help_addr; have := L.addr_pp1; have := L.pp_blk1
  have := L.blocks_top; have := L.top_cb; have := L.cb_rec; have := L.rb3_top
  have := L.recTop_dim; have hmb := L.mb_f; have := L.K_pos
  have hp2 := Nat.two_pow_pos (u "w1")
  have hd : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase" := by
    have := Nat.mul_le_mul_right (u "dlogStride") (show 1 ≤ u "K" from L.K_pos); omega
  have hpt : u "ppBase" ≤ u "top" := by
    have := Nat.mul_le_mul_right (u "restStride") (show 1 ≤ u "K" from L.K_pos); omega
  have hrb : u "recBase" ≤ rb3 u := by unfold rb3; omega
  have vz : toN (SExpr.evalF gDefs FL cx (.var "z")) = x.1 := valN_toN (valN_var _ _ _ _ _ (hw _))
  have vy : toN (SExpr.evalF gDefs FL cx (.var "y")) = x.2.1 :=
    valN_toN (valN_var _ _ _ _ _ (hw _))
  have vsv : toN (SExpr.evalF gDefs FL cx (.var "s")) = x.2.2 :=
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
  have ecw := ecw_at FL hFL c u hu hD hcl ha x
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
  have hsh : ∀ j, u "maskBits" ≤ j → x.2.2.testBit j = false := fun j hj ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hj))
  funext q
  simp only [pInL, zs, clr, clr3, basisOf]
  simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
    w19, w20, w21, vz, vy, vsv, vs _ _ eM',
    vs _ _ (vr "top" (by decide)), vs _ _ ecw, vs _ _ (vr "recTop" (by decide))]
  simp only [labL, Nat.zero_testBit, ite_self]
  rcases Nat.lt_or_ge q (u "expBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "expBase" + u "m") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "dlogBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "dlogBase" + 3 * (u "D" + 2)) with h | h
  · rcases OnePrimeFramed.mod3 (q - u "dlogBase") with
      hm | hm | hm <;> pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "accBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "accBase" + 3 * (u "f" + 2)) with h | h
  · rcases Nat.lt_or_ge q (u "accBase" + 3 * u "maskBits") with h' | h'
    · rcases OnePrimeFramed.mod3 (q - u "accBase") with
        hm | hm | hm <;> pl_branch hhigh, hsh, q
    · rcases Nat.lt_or_ge q (u "accBase" + 3 * (u "f" + 1)) with h'' | h'' <;>
        rcases OnePrimeFramed.mod3 (q - u "accBase") with hm | hm | hm <;> pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "resBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "helpBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "addrBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "ppBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "top") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "cb") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "cb" + u "P" * pW u) with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "recBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "recTop") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "dim") with h | h
  · pl_branch hhigh, hsh, q
  pl_branch hhigh, hsh, q

/-- the `ensures` writer at a member writes the row label with the last dlog word and the
accumulated residue -/
theorem out_basisL (TB : Tables) (hT : TB.At c) (hF : 2 * u "P" + u "W1" + u "w1" + u "w4" + 21 ≤ FL)
    (hz : x.1 < 2 ^ u "dim") :
    basisOf gDefs FL (pctx c x) pOutL (fun _ ↦ false) =
      labL u x.1 x.2.1 (dAf TB (vk u (u "P")) x.2.1)
        ((x.2.2 + pre TB u (u "P") x.2.1) % u "trunc") := by
  have hD := L.D2; have hcl := L.clD; have ha := L.W3a2
  set cx := pctx c x with hcx
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := L.exp_dlog; have := L.dlog_acc; have := L.dstride; have := L.acc_buf; have := L.buf_res
  have := L.res_help; have := L.help_addr; have := L.addr_pp1; have := L.pp_blk1
  have := L.blocks_top; have := L.top_cb; have := L.cb_rec; have := L.rb3_top
  have := L.recTop_dim; have := L.K_pos
  have hp2 := Nat.two_pow_pos (u "w1")
  have hd : u "dlogBase" + 3 * (u "D" + 2) ≤ u "accBase" := by
    have := Nat.mul_le_mul_right (u "dlogStride") (show 1 ≤ u "K" from L.K_pos); omega
  have hpt : u "ppBase" ≤ u "top" := by
    have := Nat.mul_le_mul_right (u "restStride") (show 1 ≤ u "K" from L.K_pos); omega
  have hrb : u "recBase" ≤ rb3 u := by unfold rb3; omega
  have vz : toN (SExpr.evalF gDefs FL cx (.var "z")) = x.1 := valN_toN (valN_var _ _ _ _ _ (hw _))
  have vy : toN (SExpr.evalF gDefs FL cx (.var "y")) = x.2.1 :=
    valN_toN (valN_var _ _ _ _ _ (hw _))
  have vd : toN (SExpr.evalF gDefs FL cx (.app "dlogAfter" [.var "P", .var "y"])) =
      dAf TB (vk u (u "P")) x.2.1 := by
    obtain ⟨G', hG⟩ : ∃ G', FL = G' + 2 * u "P" + u "W1" + u "w1" + 10 :=
      ⟨FL - (2 * u "P" + u "W1" + u "w1" + 10), by omega⟩
    rw [hG, dAf_vk]
    exact valN_toN (HoareDlogAfter.dlogAfter_app_value (u "P") G' cx (.var "P") (.var "y")
      (u "P") (u "mx") (u "D") (u "w1") (u "W1") x.2.1 TB hT
      (hvv "P" (by decide)) (hvv "mx" (by decide)) (hvv "D" (by decide)) (hvv "w1" (by decide))
      (hvv "W1" (by decide)) (valN_var _ _ _ _ _ (hvv "P" (by decide)))
      (valN_var _ _ _ _ _ (hw "y")))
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
      (lt_of_lt_of_le (Nat.two_pow_pos _) L.mb_trunc))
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
  have ecw := ecw_at FL hFL c u hu hD hcl ha x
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
  simp only [pOutL, coreL, zs, clr, clr3, basisOf]
  simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w19,
    w21, vz, vy, vd, ve, vs _ _ eM', vs _ _ (vr "top" (by decide)),
    vs _ _ ecw, vs _ _ (vr "recTop" (by decide))]
  simp only [labL]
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
  rcases Nat.lt_or_ge q (u "cb" + u "P" * pW u) with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "recBase") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "recTop") with h | h
  · pl_branch hhigh, hhigh, q
  rcases Nat.lt_or_ge q (u "dim") with h | h
  · pl_branch hhigh, hhigh, q
  pl_branch hhigh, hhigh, q

end member

end Concrete

#verify_clean Concrete.in_basisL
#verify_clean Concrete.out_basisL

end FormalRV.Audit.Gidney2025Fixed.Lanes
