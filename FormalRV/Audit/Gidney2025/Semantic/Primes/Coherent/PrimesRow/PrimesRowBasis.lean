import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesLoop3
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRowBasis

/-!
# The `gPrimes` row's `assumes` writer at one member

This module evaluates the `gPrimes` row's writers at one member of its family, pointwise: from a member's
context `pctx` (the spectator word, the exponent and the input accumulator), `in_basis` shows that the
`assumes` writer writes the loop label before the first prime. The `ensures` writer is handled in
`PrimesRowBasis2`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open HoareLoop4LawNumeric (bind_values)
open OnePrimeFramed (wb_skip1 wb_hit1 wb_skip3 wb_hit3 cl_skip1 cl_hit1 cl_skip3 cl_hit3 mod3
  e3D e3f2 e3f1 eM zs clr clr3 core cwE pW dAf)

/-- close a wire's branch by a word's clean high bits -/
macro "hi_close " hh:term "," q:term : tactic =>
  `(tactic| first | exact ($hh $q (by omega)).symm | exact $hh $q (by omega))

/-- one wire's branch, with the accumulator word's high cells clean -/
macro "pl_branch " hh:term "," hs:term "," q:term : tactic => `(tactic| (
  simp (disch := omega) only [OnePrimeFramed.wb_skip1, OnePrimeFramed.wb_hit1,
    OnePrimeFramed.wb_skip3, OnePrimeFramed.wb_hit3, OnePrimeFramed.cl_skip1,
    OnePrimeFramed.cl_hit1, OnePrimeFramed.cl_skip3, OnePrimeFramed.cl_hit3,
    FormalRV.Audit.Gidney2025.HoareConstAddCoherent.testBit_div_pow, ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | hi_close $hh, $q | hi_close $hs, _))

/-- a member's context: the spectator word, the exponent and the input accumulator -/
def pctx (c : Ctx) (x : Nat × Nat × Nat) : Ctx :=
  ((c.withVar "z" (x.1 : ℂ)).withVar "y" (x.2.1 : ℂ)).withVar "s" (x.2.2 : ℂ)

/-- its values -/
def pval (u : String → Nat) (x : Nat × Nat × Nat) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update u "z" x.1) "y" x.2.1) "s" x.2.2

theorem pctx_values (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (x : Nat × Nat × Nat) : ∀ s, (pctx c x).lookupVar s = (pval u x s : ℂ) :=
  bind_values _ _ (bind_values _ _ (bind_values c u hu "z" _) "y" _) "s" _

theorem pval_ne (u : String → Nat) (x : Nat × Nat × Nat) (s : String) (h : s ∉ ["z", "y", "s"]) :
    pval u x s = u s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [pval, Symbolic.Env.update, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2]

theorem pW_pval (u : String → Nat) (x : Nat × Nat × Nat) : pW (pval u x) = pW u := by
  simp [pW, OnePrimeFramed.l2W, HoareLoop3Coherent.spanN, HoareUnloop3RecordSource.fourthWidth, OnePrimeFramed.u3W,
    HoareLoop1LookupContract.recordStride, pval, Symbolic.Env.update]

section member
variable (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (TB : Tables) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hT : TB.At c) (G : PGeo u) (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D")
  (ha : 2 ≤ u "W3a") (x : Nat × Nat × Nat)
include hFL hu G hD hcl ha

omit G in
/-- the records' end -/
theorem ecw_at :
    SExpr.evalF gDefs FL (pctx c x) (.add (.var "cb") (cwE (.var "P"))) =
      ((u "cb" + u "P" * pW u : Nat) : ℂ) := by
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → (pctx c x).lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := cw_at FL hFL (pctx c x) (pval u x) hw
    (by rw [pval_ne u x "D" (by decide)]; exact hD)
    (by rw [pval_ne u x "D" (by decide), pval_ne u x "cl" (by decide)]; exact hcl)
    (by rw [pval_ne u x "W3a" (by decide)]; exact ha) (.var "P") (u "P")
    (valN_var _ _ _ _ _ (hvv "P" (by decide)))
  rw [pW_pval] at this
  exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvv "cb" (by decide))) this

/-- the `assumes` writer at a member writes the loop label before the first prime -/
theorem in_basis (hz : x.1 < 2 ^ u "dim") (hs : x.2.2 < 2 ^ u "maskBits") :
    basisOf gDefs FL (pctx c x) pIn (fun _ ↦ false) = glab TB u 0 x := by
  set cx := pctx c x with hcx
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_dim; have := G.top_cb; have := G.recs; have := G.rec_top
  have := G.recTop_dim; have hmb := G.mb_f
  have := G.help_addr; have := G.addr_pp; have := G.pp_top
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
  unfold glab
  rw [dAf_vk_zero, pre_zero, Nat.add_zero,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hs G.mb_trunc)]
  simp only [pIn, zs, clr, clr3, basisOf]
  simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
    w19, w20, w21, vz, vy, vsv, vs _ _ eM', vs _ _ e3D', vs _ _ e3f2',
    vs _ _ (vr "top" (by decide)), vs _ _ ecw, vs _ _ (vr "recTop" (by decide))]
  simp only [labU, Nat.zero_testBit, ite_self]
  rcases Nat.lt_or_ge q (u "expBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "expBase" + u "m") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "dlogBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "dlogBase" + 3 * (u "D" + 2)) with h | h
  · rcases mod3 (q - u "dlogBase") with
      hm | hm | hm <;> pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "accBase") with h | h
  · pl_branch hhigh, hsh, q
  rcases Nat.lt_or_ge q (u "accBase" + 3 * (u "f" + 2)) with h | h
  · rcases Nat.lt_or_ge q (u "accBase" + 3 * u "maskBits") with h' | h'
    · rcases mod3 (q - u "accBase") with
        hm | hm | hm <;> pl_branch hhigh, hsh, q
    · rcases Nat.lt_or_ge q (u "accBase" + 3 * (u "f" + 1)) with h'' | h'' <;>
        rcases mod3 (q - u "accBase") with hm | hm | hm <;> pl_branch hhigh, hsh, q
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

end member

end FormalRV.Audit.Gidney2025.PrimesFramed
