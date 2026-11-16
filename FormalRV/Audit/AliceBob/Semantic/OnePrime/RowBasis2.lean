import FormalRV.Audit.AliceBob.Semantic.OnePrime.RowBasis
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRowBasis2

/-!
# The `abOnePrime` row's `ensures` writer at one member

The `abOnePrime` row has the `ensures` column of Gidney2025's `gOnePrime` row (`abrow_ensures_ofam`): the
family `ofam` on the writer `oOut`. This module shows, from the scalar facts `ABNum` of the `abOnePrime`
row's `requires`, that this writer at one member of the family writes the master family's output label
(`out_basis`), using the accumulator word the `ensures` writes (`acc_value`). It follows Gidney2025's
`OnePrimeRowBasis2`.

`acc_value` reads no scalar fact of the `requires`: it holds at every context that binds the names to
numbers, for a prime above one and a positive `trunc`. `out_basis` reads the unit's layout `OPGeo` and
the bounds `2 ≤ D`, `2 ≤ W3a`, `2 ≤ w1`, `1 ≤ f` and the first loop's workspace bounds. Neither of the
two bounds that `ABNum` weakens (`W3a*w3 ≤ cl + 1`, `ell ≤ W4*w4`) enters.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open HoareDlogTables (Tables)
open ResourceProof (gDefs)

/-- the accumulator word the `ensures` writes at a member: the member's accumulator plus the
prime's contributions, modulo `trunc` -/
theorem acc_value (FL : Nat) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c) (hp1 : 1 < TB.pr (v "i"))
    (x : Nat × Nat × Nat) (hFL : 2 * v "i" + v "W1" + v "w1" + v "w4" + 21 ≤ FL)
    (htr : 0 < v "trunc") :
    SExpr.evalF gDefs FL (mctx c x)
      (.mod (.add (.var "a") (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]]))
        (.var "trunc")) =
      (((x.2.2 + accSum TB v (TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i")) (v "W4")) %
        v "trunc" : Nat) : ℂ) := by
  have hw := mctx_values c v hv x
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → (mctx c x).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, mval_ne v x s hs]
  obtain ⟨G, hG⟩ : ∃ G, FL = G + 2 * v "i" + v "W1" + v "w1" + v "w4" + 20 :=
    ⟨FL - (2 * v "i" + v "W1" + v "w1" + v "w4" + 20), by omega⟩
  have e := HoareContributionValues.accResidue_app_value (v "i") G (mctx c x) (.var "i")
    (.var "y") (v "P") (v "mx") (v "D") (v "w1") (v "W1") (v "W4") (v "w4") x.2.1
    TB hT (v "modN") (v "shT") (hvv "modN" (by decide))
    (hvv "shT" (by decide)) (hvv "P" (by decide)) (hvv "mx" (by decide)) (hvv "D" (by decide))
    (hvv "w1" (by decide))
    (hvv "W1" (by decide)) (hvv "W4" (by decide)) (hvv "w4" (by decide))
    (fun f ↦ valN_var _ _ _ _ _ (hvv "i" (by decide))) (fun f ↦ valN_var _ _ _ _ _ (hw "y"))
  rw [← hG] at e
  have hc : HoareContributionValues.contributionValue TB (v "P") (v "modN") (v "shT") (v "W4")
      (v "w4") (v "i") (HoareContributionValues.residueValue TB (v "P") (v "D")
        (v "w1") (v "W1") (v "i") x.2.1) =
      accSum TB v (TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i")) (v "W4") := by
    rw [HoareContributionValues.residueValue_of_lt _ _ _ _ _ _ _ hp1]
    rfl
  rw [← hc]
  exact valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "a")) e)
    (valN_var _ _ _ _ _ (hvv "trunc" (by decide))) htr

/-- the `ensures` writer of the `abOnePrime` row at a member writes the master family's output
label -/
theorem out_basis (FL : Nat) (c : Ctx) (TB : Tables) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c) (hp1 : 1 < TB.pr (v "i")) (N : ABNum v)
    (x : Nat × Nat × Nat) (hFL : 2 * v "i" + v "W1" + v "w1" + v "w4" + 21 ≤ FL)
    (hz : x.1 < 2 ^ v "dim") (htr : 0 < v "trunc") :
    basisOf gDefs FL (mctx c x) oOut (fun _ ↦ false) =
      oneLab v [] x.1 x.2.1 (dAf1 TB v x.2.1)
        ((x.2.2 + accSum TB v (TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i")) (v "W4")) %
          v "trunc") 0 0 := by
  set cx := mctx c x with hcx
  have hw := mctx_values c v hv x
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → cx.lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, mval_ne v x s hs]
  have g := N.geo
  have := N.D2; have := N.W3a2; have := N.w1two; have := N.f1
  have := N.addr_pp1; have := N.pp_top1
  have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.recs_fit; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hrbv : rb v = v "recBase" + v "i" * ((v "W3a" - 2) * v "W3b" + 2) := rfl
  have o1 : v "ppBase" ≤ v "top" := le_trans (Nat.le_add_right _ _) N.pp_top1
  have o2 : v "addrBase" ≤ v "ppBase" := by have := N.addr_pp1; omega
  have o3 : rb v ≤ v "recTop" := by have := g.rb_top; omega
  have hrb1 : v "recBase" + (v "i" + 1) * ((v "W3a" - 2) * v "W3b" + 2) = rb v + rs v := by
    unfold rb rs; ring
  have vz : toN (SExpr.evalF gDefs FL cx (.var "z")) = x.1 := valN_toN (valN_var _ _ _ _ _ (hw _))
  have vy : toN (SExpr.evalF gDefs FL cx (.var "y")) = x.2.1 :=
    valN_toN (valN_var _ _ _ _ _ (hw _))
  have ve := valN_toN (acc_value FL c TB v hv hT hp1 x (by omega) htr)
  have vd : toN (SExpr.evalF gDefs FL cx
      (.app "dlogAfter" [.add (.var "i") (.lit 1), .var "y"])) = dAf1 TB v x.2.1 := by
    obtain ⟨G, hG⟩ : ∃ G, FL = G + 2 * (v "i" + 1) + v "W1" + v "w1" + 10 :=
      ⟨FL - (2 * (v "i" + 1) + v "W1" + v "w1" + 10), by omega⟩
    rw [hG]
    have e := HoareDlogAfter.dlogAfter_app_value (v "i" + 1) G cx (.add (.var "i") (.lit 1))
      (.var "y") (v "P") (v "mx") (v "D") (v "w1") (v "W1") x.2.1 TB hT
      (hvv "P" (by decide))
      (hvv "mx" (by decide)) (hvv "D" (by decide)) (hvv "w1" (by decide))
      (hvv "W1" (by decide))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvv "i" (by decide)))
        (evalF_lit_any _ _ _ _))
      (valN_var _ _ _ _ _ (hw "y"))
    rw [valN_toN e, HoareDlogValues.dPrevN_succ_row]
    rfl
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs FL cx lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs FL cx ((SExpr.var "z").shr lo)) = x.1 / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "z")) hl)
  have eM' : SExpr.evalF gDefs FL cx eM = ((v "expBase" + v "m" : Nat) : ℂ) := by
    unfold eM; valn hvv, hw
  have e3D' : SExpr.evalF gDefs FL cx e3D = ((v "dlogBase" + 3 * (v "D" + 2) : Nat) : ℂ) := by
    unfold e3D; valn hvv, hw
  have e3f2' : SExpr.evalF gDefs FL cx e3f2 = ((v "accBase" + 3 * (v "f" + 2) : Nat) : ℂ) := by
    unfold e3f2; valn hvv, hw
  have e3f1' : SExpr.evalF gDefs FL cx e3f1 = ((v "accBase" + 3 * (v "f" + 1) : Nat) : ℂ) := by
    unfold e3f1; valn hvv, hw
  have ecw : SExpr.evalF gDefs FL cx (.add (.var "cb") cwPi) =
      ((v "cb" + (v "P" - v "i") * pW v : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvv "cb" (by decide)))
      (cw_value FL c v hv N x _ _ (fun f ↦ valN_sub _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (hvv "P" (by decide)))
        (valN_var _ _ _ _ _ (hvv "i" (by decide))) g.i_lt.le) (by omega))
  have ecw1 : SExpr.evalF gDefs FL cx (.add (.var "cb") (cwE (.lit 1))) =
      ((v "cb" + pW v : Nat) : ℂ) := by
    have := evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvv "cb" (by decide)))
      (cw_value FL c v hv N x 1 _ (fun f ↦ evalF_lit_any _ _ _ _) (by omega))
    rwa [Nat.one_mul] at this
  have erb : SExpr.evalF gDefs FL cx (rbE (.var "i")) = ((rb v : Nat) : ℂ) := by
    unfold rbE rsE; valn hvv, hw
    all_goals omega
  have erb1 : SExpr.evalF gDefs FL cx (rbE (.add (.var "i") (.lit 1))) =
      ((rb v + rs v : Nat) : ℂ) := by
    rw [← hrb1]; unfold rbE rsE; valn hvv, hw
    all_goals omega
  have vr (s : String) (h : s ∉ ["z", "y", "a"]) :
      SExpr.evalF gDefs FL cx (.var s) = (v s : ℂ) := valN_var _ _ _ _ _ (hvv s h)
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
      strideWires (v "accBase" + 3 * (v "f" + 1) + 1) 1 1 := by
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
  have w18 := wires_range_q gDefs FL cx _ _ _ _ ecw1 ecw
  have w19 := wires_range_q gDefs FL cx _ _ _ _ ecw erb
  have w20 := wires_range_q gDefs FL cx _ _ _ _ erb1 (vr "recTop" (by decide))
  have w21 := wires_range_q gDefs FL cx _ _ _ _ (vr "recTop" (by decide)) (vr "dim" (by decide))
  have n3 : ∀ a k, (a + 3 * (k + 2) + 1 - (a + 1) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n3' : ∀ a k, (a + 3 * (k + 2) + 2 - (a + 2) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n30 : ∀ a k, (a + 3 * (k + 2) - a + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n31 : ∀ a k, (a + 3 * (k + 1) + 1 - (a + 1) + 3 - 1) / 3 = k + 1 := fun a k => by omega
  rw [n30] at w4 w8; rw [n3] at w5; rw [n3'] at w6 w11; rw [n31] at w9
  have hhigh : ∀ q, v "dim" ≤ q → x.1.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  funext q
  simp only [oOut, core, zs, clr, clr3, basisOf]
  simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
    w19, w20, w21, vz, vy, vd, vs _ _ eM', vs _ _ e3D', vs _ _ e3f2',
    vs _ _ (vr "top" (by decide)), vs _ _ ecw, vs _ _ (vr "recTop" (by decide))]
  simp only [oneLab, List.not_mem_nil, Nat.zero_testBit, ite_self, ↓reduceIte]
  rcases Nat.lt_or_ge q (v "expBase") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "expBase" + v "m") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "dlogBase") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "dlogBase" + 3 * (v "D" + 2)) with h | h
  · rcases mod3 (q - v "dlogBase") with
      hm | hm | hm <;> cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "accBase") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "accBase" + 3 * (v "f" + 2)) with h | h
  · rcases Nat.lt_or_ge q (v "accBase" + 3 * (v "f" + 1)) with h' | h'
    · rcases mod3 (q - v "accBase") with
        hm | hm | hm <;> cl_branch hhigh, q
    · rcases mod3 (q - v "accBase") with
        hm | hm | hm <;> cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "resBase") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "helpBase") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "addrBase") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "ppBase") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "top") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "cb") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "cb" + pW v) with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "cb" + (v "P" - v "i") * pW v) with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (rb v) with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (rb v + rs v) with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "recTop") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "dim") with h | h
  · cl_branch hhigh, q
  cl_branch hhigh, q

#verify_clean acc_value
#verify_clean out_basis

end FormalRV.Audit.AliceBob.Semantic.OnePrime
