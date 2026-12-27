import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRun
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRowShape
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionValues

/-!
# The `gOnePrime` row's `assumes` writer at one member

This module evaluates the row's writers at one member of its family, pointwise: band-by-band skip and hit
lemmas (`wb_skip1`, `wb_hit1`, `cl_skip1`, `cl_hit1` and their rail-3 forms), a member's context `mctx`, the
record width `cw_value`, and `in_basis`, which shows that the `assumes` writer writes the master family's
input label. The `ensures` writer is handled in `OnePrimeRowBasis2`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open HoarePrimeRecordWidth (width_app_value)

/-! ### One band at one wire: skipped, or hit -/

theorem wb_skip1 (a n x : Nat) (f : Nat → Bool) (q : Nat) (h : ¬ (a ≤ q ∧ q < a + n)) :
    writeBits (strideWires a 1 n) x f q = f q := by rw [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.writeBits_ite1, ite_eq_right h]
theorem wb_hit1 (a n x : Nat) (f : Nat → Bool) (q : Nat) (h : a ≤ q ∧ q < a + n) :
    writeBits (strideWires a 1 n) x f q = x.testBit (q - a) := by rw [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.writeBits_ite1, ite_eq_left h]
theorem wb_skip3 (a n x : Nat) (f : Nat → Bool) (q : Nat)
    (h : ¬ (a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0)) :
    writeBits (strideWires a 3 n) x f q = f q := by rw [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.writeBits_ite3, ite_eq_right h]
theorem wb_hit3 (a n x : Nat) (f : Nat → Bool) (q : Nat)
    (h : a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0) :
    writeBits (strideWires a 3 n) x f q = x.testBit ((q - a) / 3) := by
  rw [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.writeBits_ite3, ite_eq_left h]
theorem cl_skip1 (a n : Nat) (g : Nat → Bool) (q : Nat) (h : ¬ (a ≤ q ∧ q < a + n)) :
    (strideWires a 1 n).foldl (fun g w ↦ setAt g w false) g q = g q := by
  rw [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.clear_ite1, ite_eq_right h]
theorem cl_hit1 (a n : Nat) (g : Nat → Bool) (q : Nat) (h : a ≤ q ∧ q < a + n) :
    (strideWires a 1 n).foldl (fun g w ↦ setAt g w false) g q = false := by
  rw [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.clear_ite1, ite_eq_left h]
theorem cl_skip3 (a n : Nat) (g : Nat → Bool) (q : Nat)
    (h : ¬ (a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0)) :
    (strideWires a 3 n).foldl (fun g w ↦ setAt g w false) g q = g q := by
  rw [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.clear_ite3, ite_eq_right h]
theorem cl_hit3 (a n : Nat) (g : Nat → Bool) (q : Nat)
    (h : a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0) :
    (strideWires a 3 n).foldl (fun g w ↦ setAt g w false) g q = false := by
  rw [FormalRV.Audit.Gidney2025.HoareConstAddCoherent.clear_ite3, ite_eq_left h]

/-- one wire's branch: skip every band above the one it sits in, read that band, decide the
label's tests, then compare the two bits -/
macro "cl_branch " hh:term "," q:term : tactic => `(tactic| (
  simp (disch := omega) only [wb_skip1, wb_hit1, wb_skip3, wb_hit3, cl_skip1, cl_hit1, cl_skip3,
    cl_hit3, FormalRV.Audit.Gidney2025.HoareConstAddCoherent.testBit_div_pow, ite_eq_left, ite_eq_right] <;>
  first | rfl | (congr 1; omega) | exact ($hh $q (by omega)).symm | exact $hh $q (by omega)))

theorem mod3 (n : Nat) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega

/-- a member's context: the spectator word, the exponent and the accumulator bound -/
def mctx (c : Ctx) (x : Nat × Nat × Nat) : Ctx :=
  ((c.withVar "z" (x.1 : ℂ)).withVar "y" (x.2.1 : ℂ)).withVar "a" (x.2.2 : ℂ)

/-- its values -/
def mval (v : String → Nat) (x : Nat × Nat × Nat) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update v "z" x.1) "y" x.2.1) "a" x.2.2

theorem mctx_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (x : Nat × Nat × Nat) : ∀ s, (mctx c x).lookupVar s = (mval v x s : ℂ) :=
  bind_values _ _ (bind_values _ _ (bind_values c v hv "z" _) "y" _) "a" _

theorem mval_ne (v : String → Nat) (x : Nat × Nat × Nat) (s : String) (h : s ∉ ["z", "y", "a"]) :
    mval v x s = v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [mval, Symbolic.Env.update, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2]

theorem pW_mval (v : String → Nat) (x : Nat × Nat × Nat) : pW (mval v x) = pW v := rfl

section member
variable (FL : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (hT : TB.At c) (N : OPNum v) (x : Nat × Nat × Nat)
include hv N

/-- the width of the records from the `k`-th prime on -/
theorem cw_value (k : Nat) (K : SExpr) (hK : ∀ f, SExpr.evalF gDefs f (mctx c x) K = (k : ℂ))
    (hFL : 1 ≤ FL) :
    SExpr.evalF gDefs FL (mctx c x) (cwE K) = ((k * pW v : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, FL = G + 1 := ⟨FL - 1, by omega⟩
  have g := N.geo
  rw [cwE, width_app_value G (mctx c x) (mval v x) K k (mctx_values c v hv x) (hK G),
    ← pW_int (mval v x) N.D2 g.clD N.W3a2, pW_mval]
  push_cast; ring

include hT in
/-- the `assumes` writer at a member writes the master family's input label -/
theorem in_basis (hFL : 2 * v "i" + v "W1" + v "w1" + 12 ≤ FL) (hz : x.1 < 2 ^ v "dim") :
    basisOf gDefs FL (mctx c x) oIn (fun _ ↦ false) =
      oneLab v [] x.1 x.2.1 (dAf TB v x.2.1) x.2.2 0 0 := by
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
  -- the words
  have vz : toN (SExpr.evalF gDefs FL cx (.var "z")) = x.1 := valN_toN (valN_var _ _ _ _ _ (hw _))
  have vy : toN (SExpr.evalF gDefs FL cx (.var "y")) = x.2.1 :=
    valN_toN (valN_var _ _ _ _ _ (hw _))
  have va : toN (SExpr.evalF gDefs FL cx (.var "a")) = x.2.2 :=
    valN_toN (valN_var _ _ _ _ _ (hw _))
  have vd : toN (SExpr.evalF gDefs FL cx (.app "dlogAfter" [.var "i", .var "y"])) =
      dAf TB v x.2.1 := by
    obtain ⟨G, hG⟩ : ∃ G, FL = G + 2 * v "i" + v "W1" + v "w1" + 10 :=
      ⟨FL - (2 * v "i" + v "W1" + v "w1" + 10), by omega⟩
    rw [hG]
    exact valN_toN (HoareDlogAfter.dlogAfter_app_value (v "i") G cx (.var "i") (.var "y")
      (v "P") (v "mx") (v "D") (v "w1") (v "W1") x.2.1 TB hT
      (hvv "P" (by decide))
      (hvv "mx" (by decide)) (hvv "D" (by decide)) (hvv "w1" (by decide))
      (hvv "W1" (by decide)) (valN_var _ _ _ _ _ (hvv "i" (by decide)))
      (valN_var _ _ _ _ _ (hw "y")))
  have vs (lo : SExpr) (l : Nat) (hl : SExpr.evalF gDefs FL cx lo = (l : ℂ)) :
      toN (SExpr.evalF gDefs FL cx ((SExpr.var "z").shr lo)) = x.1 / 2 ^ l :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "z")) hl)
  -- the band ends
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
  have erb : SExpr.evalF gDefs FL cx (rbE (.var "i")) = ((rb v : Nat) : ℂ) := by
    unfold rbE rsE; valn hvv, hw
    all_goals omega
  have vr (s : String) (h : s ∉ ["z", "y", "a"]) :
      SExpr.evalF gDefs FL cx (.var s) = (v s : ℂ) := valN_var _ _ _ _ _ (hvv s h)
  have lit (n : Nat) := evalF_lit_any gDefs FL cx n
  have e1 (a : SExpr) (k n : Nat) (h : SExpr.evalF gDefs FL cx a = (n : ℂ)) :
      SExpr.evalF gDefs FL cx (.add a (.lit k)) = ((n + k : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ h (lit k)
  -- the bands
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
  have w18 := wires_range_q gDefs FL cx _ _ _ _ (vr "cb" (by decide)) ecw
  have w19 := wires_range_q gDefs FL cx _ _ _ _ ecw erb
  have w20 := wires_range_q gDefs FL cx _ _ _ _ erb (vr "recTop" (by decide))
  have w21 := wires_range_q gDefs FL cx _ _ _ _ (vr "recTop" (by decide)) (vr "dim" (by decide))
  have n3 : ∀ a k, (a + 3 * (k + 2) + 1 - (a + 1) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n3' : ∀ a k, (a + 3 * (k + 2) + 2 - (a + 2) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n30 : ∀ a k, (a + 3 * (k + 2) - a + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n31 : ∀ a k, (a + 3 * (k + 1) + 1 - (a + 1) + 3 - 1) / 3 = k + 1 := fun a k => by omega
  rw [n30] at w4 w8; rw [n3] at w5; rw [n3'] at w6 w11; rw [n31] at w9
  have hhigh : ∀ q, v "dim" ≤ q → x.1.testBit q = false := fun q hq ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) hq))
  funext q
  simp only [oIn, core, zs, clr, clr3, basisOf]
  simp only [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
    w19, w20, w21, vz, vy, va, vd, vs _ _ eM', vs _ _ e3D', vs _ _ e3f2',
    vs _ _ (vr "top" (by decide)), vs _ _ ecw, vs _ _ (vr "recTop" (by decide))]
  simp only [oneLab, List.not_mem_nil, ite_false, Nat.zero_testBit, ite_self, ↓reduceIte]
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
  rcases Nat.lt_or_ge q (v "cb" + (v "P" - v "i") * pW v) with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (rb v) with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "recTop") with h | h
  · cl_branch hhigh, q
  rcases Nat.lt_or_ge q (v "dim") with h | h
  · cl_branch hhigh, q
  cl_branch hhigh, q

end member

end FormalRV.Audit.Gidney2025.OnePrimeFramed
