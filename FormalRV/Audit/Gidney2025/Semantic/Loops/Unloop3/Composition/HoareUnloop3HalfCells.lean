import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3HalfLowering

/-! # `gUnloop3HalfA` / `gUnloop3HalfB`: the trip cells

Each half is `for 0 ≤ k2 < W3b` over the step. A trip's block of the step's own seventeen
conjuncts at the trip's arguments (`blockBody`) is read by `block_req` (the two slot conjuncts at
ℤ, everything else at ℕ) into the step layout `StepReq`; `half_geometry` fits the half band and puts
every trip's slot above it. The halves' rows themselves are the coherent rows of
`Loops/Unloop3/Coherent`, which read their `requires` through these cells. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3HalfCells

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Arithmetic FormalRV.Arithmetic
open ResourceProof (gDefs gGadgets gU3SReq)
open HoareUnloop3HalfLowering
open HoareUnloop3StepCells (bandWidth lkRecords Layout addrC ppZ carryZ flagC band lkE ellE relE widthE cbWidthE geo mem_zeroBand_add fit_of_zeroBand addrC_fit ppZ_fit carryZ_fit flagC_fit relW addrBand carryBand flagBand rowOutput withAddr addr_values)
open HoareLoop3CopyContract (copyC)
open HoareUnloop3StepLowering (lookupCmd subCmd mx1Cmd cxCmd condAddCmd hCmd meas1Cmd
  fix1Cmd fixPCmd meas2Cmd fix2Cmd cmpCmd mx2Cmd condCmd ppLCmd ppHCmd phaseCom
  phaseACmd phaseBCmd relLCmd relHCmd release records fixup flag)
open HoareTailRow (triple_lists satCells_append_iff triple_of_blockAt)
open FormalRV.QParamSpec.Hoare (fit_app)
open HoareAddNoCarryAvoids (addNoCarryComAt_avoids)
open HoareLoop1CopyCells (wordCells)

qparmspec_def gU3HAReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3HalfA"
qparmspec_def gU3HBReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop3HalfB"

/-- the parsed row of a half -/
def row (high : Bool) : SpecBlock := if high then gU3HBReq else gU3HAReq

/-! ## §1 Reading a `requires` conjunct at ℤ -/

theorem valZ_nat {de : DefEnv} {fuel : Nat} {c : Ctx} {e : SExpr} {n : Nat}
    (h : SExpr.evalF de fuel c e = (n : ℂ)) :
    SExpr.evalF de fuel c e = (((n : Nat) : ℤ) : ℂ) := by
  rw [h]; push_cast; rfl

theorem valZ_add (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : ℤ)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ)) :
    SExpr.evalF de fuel c (SExpr.add a b) = ((x + y : ℤ) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; push_cast; ring

theorem valZ_sub (de : DefEnv) (fuel : Nat) (c : Ctx) (a b : SExpr) (x y : ℤ)
    (ha : SExpr.evalF de fuel c a = (x : ℂ)) (hb : SExpr.evalF de fuel c b = (y : ℂ)) :
    SExpr.evalF de fuel c (SExpr.sub a b) = ((x - y : ℤ) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; push_cast; ring

theorem int_le_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : ℤ)
    (hl : SExpr.evalF de fuel c l = (a : ℂ)) (hr : SExpr.evalF de fuel c r = (b : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.le l r)) : a ≤ b := by
  simp only [SProp'.holds, hl, hr, toI_intCast] at h
  exact h

theorem int_lt_of_holds (de : DefEnv) (fuel : Nat) (c : Ctx) (l r : SExpr) (a b : ℤ)
    (hl : SExpr.evalF de fuel c l = (a : ℂ)) (hr : SExpr.evalF de fuel c r = (b : ℂ))
    (h : SProp'.holds de fuel c (SProp'.cmp CmpOp.lt l r)) : a < b := by
  simp only [SProp'.holds, hl, hr, toI_intCast] at h
  exact h

/-- the width pieces at a context whose `w3`/`ell` read as given -/
theorem lk_at (F : Nat) (c : Ctx) (w3 : Nat)
    (hw3 : SExpr.evalF gDefs F c (.var "w3") = (w3 : ℂ)) :
    SExpr.evalF gDefs F c lkE = ((2 * (2 ^ (2 * w3) - 2 * w3 - 1) : Nat) : ℂ) := by
  have lit (n : Nat) := evalF_lit_any gDefs F c n
  have h1 : 2 * w3 < 2 ^ (2 * w3) := Nat.lt_two_pow_self
  exact evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_pow gDefs F c _ _ 2 (2 * w3) (lit 2) (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) hw3))
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) hw3) (by omega)) (lit 1) (by omega))

theorem rel_at (F : Nat) (c : Ctx) (w3 : Nat)
    (hw3 : SExpr.evalF gDefs F c (.var "w3") = (w3 : ℂ)) :
    SExpr.evalF gDefs F c relE = ((2 * (2 ^ w3 - w3 - 1) : Nat) : ℂ) := by
  have lit (n : Nat) := evalF_lit_any gDefs F c n
  have h2 : w3 < 2 ^ w3 := Nat.lt_two_pow_self
  exact evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
    (valN_pow gDefs F c _ _ 2 w3 (lit 2) hw3) hw3 (by omega)) (lit 1) (by omega))

theorem width_at (F : Nat) (c : Ctx) (v : String → Nat)
    (hw3 : SExpr.evalF gDefs F c (.var "w3") = (v "w3" : ℂ))
    (hell : SExpr.evalF gDefs F c (.var "ell") = (v "ell" : ℂ)) :
    SExpr.evalF gDefs F c widthE = ((bandWidth v : Nat) : ℂ) := by
  have lit (n : Nat) := evalF_lit_any gDefs F c n
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (lk_at F c (v "w3") hw3) (evalF_mul_nat _ _ _ _ _ _ _ (lit 5) hell)) (lit 5))
    (rel_at F c (v "w3") hw3)

/-- the substituted sub-expressions, as the parsed `requires` spells them -/
def jS : SExpr := ((SExpr.var "W3a").sub (.lit 1)).sub (.var "u2")
def kS : SExpr := ((SExpr.var "W3b").sub (.lit 1)).sub (.var "k2")
def cbS : SExpr := (SExpr.var "cb").add ((SExpr.var "k2").mul widthE)
def slotAS : SExpr := (SExpr.var "recBase").add (((SExpr.var "W3a").sub (.lit 2)).mul (.var "W3b"))
def slotBS : SExpr := (((((SExpr.var "recBase").add ((((SExpr.var "W3a").sub (.lit 3)).sub
  (.var "u2")).mul (.var "W3b"))).add (.var "W3b")).sub (.lit 1)).sub (.var "k2"))

/-- the trip's record base `cbE + k2*S` -/
def cbK (cbE : SExpr) : SExpr := cbE.add ((SExpr.var "k2").mul widthE)
def pow2E : SExpr := (SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "w3"))
def slotS (high : Bool) : SExpr := if high then slotBS else slotAS

/-- the step's seventeen `requires` conjuncts as every caller's `∀ k2 < W3b` block spells
them: the trip's record base is the caller's expression `cbE` -/
def blockBody (high : Bool) (cbE : SExpr) : SProp' :=
  .and (.cmp .le (.lit 2) (.var "ell")) (.and (.cmp .lt (.lit 0) (.var "w3"))
  (.and (.cmp .le (.lit 2) (.var "modulus")) (.and (.cmp .le (.lit 2) jS)
  (.and (.cmp .lt kS (.var "W3b")) (.and (.cmp .le widthE ((slotS high).sub (cbK cbE)))
  (.and (.cmp .le (.var "dlogBase") (.var "helpBase"))
  (.and (.cmp .le ((SExpr.var "helpBase").add ((SExpr.lit 3).mul ((SExpr.var "ell").add (.lit 2))))
    (.var "addrBase"))
  (.and (.cmp .le ((SExpr.var "addrBase").add ((SExpr.lit 2).mul (.var "w3"))) (.var "ppBase"))
  (.and (.cmp .le ((SExpr.var "ppBase").add pow2E) (.var "dim"))
  (.and (.cmp .le (((((cbK cbE).add lkE).add ellE).add (.lit 5)).add relE) (.var "recTop"))
  (.and (.cmp .lt ((cbK cbE).add ((slotS high).sub (cbK cbE))) (.var "recTop"))
  (.and (.cmp .le ((SExpr.var "dlogBase").add (((SExpr.lit 3).mul (jS.add (.lit 1))).mul
    (.var "w3"))) (.var "resBase"))
  (.and (.cmp .le ((SExpr.var "resBase").add (((SExpr.lit 3).mul (kS.add (.lit 1))).mul
    (.var "w3"))) (.var "helpBase"))
  (.and (.cmp .le ((SExpr.var "ppBase").add pow2E) (.var "top"))
  (.and (.cmp .le (.var "top") (cbK cbE))
  (.cmp .le (.var "recTop") (.var "dim")))))))))))))))))

theorem bandWidth_trip (v : String → Nat) (high : Bool) (k2 : Nat) :
    bandWidth (trip v high k2) = bandWidth v := rfl
theorem bandWidth_congr (w w' : String → Nat) (h3 : w' "w3" = w "w3") (he : w' "ell" = w "ell") :
    bandWidth w' = bandWidth w := by
  unfold bandWidth; rw [h3, he]

theorem bandWidth_pos (v : String → Nat) (h : 2 ≤ v "ell") : 0 < bandWidth v := by
  unfold bandWidth; omega

/-- a slot conjunct `S ≤ X - Y` says the base plus the width fits below the slot -/
theorem add_le_of_le_sub (X Y S : Nat) (hS : 0 < S) (h : S ≤ X - Y) : Y + S ≤ X := by omega
theorem trip_recTop (v : String → Nat) (high : Bool) (k2 : Nat) :
    trip v high k2 "recTop" = v "recTop" := rfl
theorem trip_dim (v : String → Nat) (high : Bool) (k2 : Nat) :
    trip v high k2 "dim" = v "dim" := rfl

/-! ## §2 The half's `requires`, trip by trip -/

/-- the step's seventeen `requires` conjuncts, as ℕ facts about its formals -/
structure StepReq (w : String → Nat) : Prop where
  ell2 : 2 ≤ w "ell"
  w_pos : 0 < w "w3"
  mod2 : 2 ≤ w "modulus"
  j2 : 2 ≤ w "j"
  k_lt : w "k" < w "W3b"
  slot_above : bandWidth w ≤ w "rOff"
  dlog_help0 : w "dlogBase" ≤ w "helpBase"
  help_addr : w "helpBase" + 3 * (w "ell" + 2) ≤ w "addrBase"
  addr_pp : w "addrBase" + 2 * w "w3" ≤ w "ppBase"
  pp_dim : w "ppBase" + 2 ^ (2 * w "w3") ≤ w "dim"
  band_top : w "cb" + bandWidth w ≤ w "recTop"
  slot_top : w "cb" + w "rOff" < w "recTop"
  dlog_res : w "dlogBase" + 3 * (w "j" + 1) * w "w3" ≤ w "resBase"
  res_help : w "resBase" + 3 * (w "k" + 1) * w "w3" ≤ w "helpBase"
  pp_top : w "ppBase" + 2 ^ (2 * w "w3") ≤ w "top"
  top_cb : w "top" ≤ w "cb"
  rec_dim : w "recTop" ≤ w "dim"

theorem StepReq.layout {w : String → Nat} (h : StepReq w) : Layout w :=
  ⟨h.ell2, h.w_pos, h.slot_above, h.help_addr, h.addr_pp, h.pp_dim, h.band_top, h.slot_top,
    h.dlog_res, h.res_help, h.pp_top, h.top_cb, h.rec_dim⟩

theorem StepReq.withAddr {w : String → Nat} (h : StepReq w) (a : Nat) :
    StepReq (withAddr w a) :=
  ⟨h.ell2, h.w_pos, h.mod2, h.j2, h.k_lt, h.slot_above, h.dlog_help0, h.help_addr, h.addr_pp,
    h.pp_dim, h.band_top, h.slot_top, h.dlog_res, h.res_help, h.pp_top, h.top_cb, h.rec_dim⟩

/-- the loop variable, bound in the context -/
def withK2 (v : String → Nat) (k2 : Nat) : String → Nat
  | "k2" => k2
  | s => v s

theorem k2_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (k2 : Nat) : ∀ s, (c.withVar "k2" (k2 : ℂ)).lookupVar s = (withK2 v k2 s : ℂ) := by
  intro s
  by_cases hs : s = "k2"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar, withK2]
  · simpa [Ctx.withVar, Ctx.lookupVar, withK2, hs, Ne.symm hs] using! hv s

theorem withK2_ne (v : String → Nat) (k2 : Nat) (s : String) (hs : s ≠ "k2") :
    withK2 v k2 s = v s := by
  simp [withK2, hs]

theorem requires_head (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (high : Bool)
    (hr : SProp'.holds gDefs F c (row high).requires) : 0 < v "W3b" := by
  cases high
  · obtain ⟨h0, -⟩ := hr
    exact lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "W3b")) h0
  · obtain ⟨h0, -⟩ := hr
    exact lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "W3b")) h0

/-- one trip of a caller's `∀ k2 < W3b` block satisfies the step's `requires`, read at the
block's context `ck` (the loop variable bound): the two slot conjuncts at ℤ, the rest at ℕ.
`w'` is the trip's value map as the caller spells it (`w' "cb"` the trip's record base). -/
theorem block_req (F : Nat) (ck : Ctx) (w : String → Nat)
    (hw : ∀ s, ck.lookupVar s = (w s : ℂ)) (high : Bool) (cbE : SExpr) (cb0 : Nat)
    (hcbE : SExpr.evalF gDefs F ck cbE = (cb0 : ℂ)) (k2 : Nat) (hk2 : k2 < w "W3b")
    (hk2v : w "k2" = k2) (w' : String → Nat) (hw'cb : w' "cb" = cb0)
    (hw' : ∀ s, s ≠ "cb" → s ≠ "k2" → w' s = w s)
    (hb : SProp'.holds gDefs F ck (blockBody high cbE)) : StepReq (trip w' high k2) := by
  have vv (s : String) := valN_var gDefs F ck s (w s) (hw s)
  have vk : SExpr.evalF gDefs F ck (.var "k2") = (k2 : ℂ) := by rw [vv "k2", hk2v]
  have lit (n : Nat) := evalF_lit_any gDefs F ck n
  have hbw' : bandWidth w' = bandWidth w :=
    bandWidth_congr w w' (hw' _ (by decide) (by decide)) (hw' _ (by decide) (by decide))
  have hw3 := hw' "w3" (by decide) (by decide)
  have hell := hw' "ell" (by decide) (by decide)
  have hmod := hw' "modulus" (by decide) (by decide)
  have hW3a := hw' "W3a" (by decide) (by decide)
  have hW3b := hw' "W3b" (by decide) (by decide)
  have hu2 := hw' "u2" (by decide) (by decide)
  have hrb := hw' "recBase" (by decide) (by decide)
  have hdl := hw' "dlogBase" (by decide) (by decide)
  have hhb := hw' "helpBase" (by decide) (by decide)
  have hab := hw' "addrBase" (by decide) (by decide)
  have hpb := hw' "ppBase" (by decide) (by decide)
  have hdim := hw' "dim" (by decide) (by decide)
  have hrt := hw' "recTop" (by decide) (by decide)
  have hres := hw' "resBase" (by decide) (by decide)
  have htop := hw' "top" (by decide) (by decide)
  have hw := width_at F ck w (vv "w3") (vv "ell")
  have hbw : bandWidth w = 2 * (2 ^ (2 * w "w3") - 2 * w "w3" - 1) + 5 * w "ell" + 5 +
    2 * (2 ^ w "w3" - w "w3" - 1) := rfl
  have hp2 := valN_pow gDefs F ck _ _ 2 (2 * w "w3") (lit 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  have hcb : SExpr.evalF gDefs F ck (cbK cbE) = ((cb0 + k2 * bandWidth w : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ hcbE (evalF_mul_nat _ _ _ _ _ _ _ vk hw)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hb
  have e1 := le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "ell") h1
  have e2 := lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "w3") h2
  have e3 := le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "modulus") h3
  have e4 := int_le_of_holds _ _ _ _ _ _ _ (valZ_nat (lit 2)) (valZ_sub _ _ _ _ _ _ _
    (valZ_sub _ _ _ _ _ _ _ (valZ_nat (vv "W3a")) (valZ_nat (lit 1))) (valZ_nat (vv "u2"))) h4
  have hj : SExpr.evalF gDefs F ck jS = ((w "W3a" - 1 - w "u2" : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 1) (by omega)) (vv "u2")
      (by omega)
  have hk' : SExpr.evalF gDefs F ck kS = ((w "W3b" - 1 - k2 : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3b") (lit 1) (by omega)) vk (by omega)
  have e7 := le_of_holds _ _ _ _ _ _ _ (vv "dlogBase") (vv "helpBase") h7
  have e8 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2)))) (vv "addrBase") h8
  have e9 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))) (vv "ppBase") h9
  have e10 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "dim") h10
  have e11 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hcb (lk_at F _ (w "w3") (vv "w3")))
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 5) (vv "ell"))) (lit 5)) (rel_at F _ (w "w3") (vv "w3")))
    (vv "recTop") h11
  have e13 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ hj (lit 1)))
      (vv "w3"))) (vv "resBase") h13
  have e14 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase")
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ hk' (lit 1)))
      (vv "w3"))) (vv "helpBase") h14
  have e15 := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "top") h15
  have e16 := le_of_holds _ _ _ _ _ _ _ (vv "top") hcb h16
  have e17 := le_of_holds _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h17
  cases high
  · have hslot : SExpr.evalF gDefs F ck (slotS false) =
        ((w "recBase" + (w "W3a" - 2) * w "W3b" : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (vv "recBase") (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) (by omega)) (vv "W3b"))
    have e6 := int_le_of_holds _ _ _ _ _ _ _ (valZ_nat hw)
      (valZ_sub _ _ _ _ _ _ _ (valZ_nat hslot) (valZ_nat hcb)) h6
    have e12 := int_lt_of_holds _ _ _ _ _ _ _ (valZ_add _ _ _ _ _ _ _ (valZ_nat hcb)
      (valZ_sub _ _ _ _ _ _ _ (valZ_nat hslot) (valZ_nat hcb))) (valZ_nat (vv "recTop")) h12
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 2 ≤ w' "ell"; omega
    · show 0 < w' "w3"; omega
    · show 2 ≤ w' "modulus"; omega
    · show 2 ≤ w' "W3a" - 1 - w' "u2"; omega
    · show w' "W3b" - 1 - k2 < w' "W3b"; omega
    · show bandWidth w' ≤ w' "recBase" + (w' "W3a" - 2) * w' "W3b" - (w' "cb" + k2 * bandWidth w')
      rw [hbw', hrb, hW3a, hW3b, hw'cb]; omega
    · show w' "dlogBase" ≤ w' "helpBase"; omega
    · show w' "helpBase" + 3 * (w' "ell" + 2) ≤ w' "addrBase"; omega
    · show w' "addrBase" + 2 * w' "w3" ≤ w' "ppBase"; omega
    · show w' "ppBase" + 2 ^ (2 * w' "w3") ≤ w' "dim"; rw [hpb, hw3, hdim]; omega
    · show w' "cb" + k2 * bandWidth w' + bandWidth w' ≤ w' "recTop"; rw [hbw', hw'cb, hrt]; omega
    · show w' "cb" + k2 * bandWidth w' + (w' "recBase" + (w' "W3a" - 2) * w' "W3b" -
        (w' "cb" + k2 * bandWidth w')) < w' "recTop"
      rw [hbw', hrb, hW3a, hW3b, hw'cb, hrt]; omega
    · show w' "dlogBase" + 3 * (w' "W3a" - 1 - w' "u2" + 1) * w' "w3" ≤ w' "resBase"
      rw [hdl, hW3a, hu2, hw3, hres]; exact e13
    · show w' "resBase" + 3 * (w' "W3b" - 1 - k2 + 1) * w' "w3" ≤ w' "helpBase"
      rw [hres, hW3b, hw3, hhb]; exact e14
    · show w' "ppBase" + 2 ^ (2 * w' "w3") ≤ w' "top"; rw [hpb, hw3, htop]; omega
    · show w' "top" ≤ w' "cb" + k2 * bandWidth w'; rw [htop, hw'cb, hbw']; omega
    · show w' "recTop" ≤ w' "dim"; omega
  · have hslot : SExpr.evalF gDefs F ck (slotS true) =
        ((w "recBase" + (w "W3a" - 3 - w "u2") * w "W3b" + w "W3b" - 1 - k2 : Nat) : ℂ) :=
      valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (vv "recBase") (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
          (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 3) (by omega)) (vv "u2") (by omega))
          (vv "W3b"))) (vv "W3b")) (lit 1) (by omega)) vk (by omega)
    have e6 := int_le_of_holds _ _ _ _ _ _ _ (valZ_nat hw)
      (valZ_sub _ _ _ _ _ _ _ (valZ_nat hslot) (valZ_nat hcb)) h6
    have e12 := int_lt_of_holds _ _ _ _ _ _ _ (valZ_add _ _ _ _ _ _ _ (valZ_nat hcb)
      (valZ_sub _ _ _ _ _ _ _ (valZ_nat hslot) (valZ_nat hcb))) (valZ_nat (vv "recTop")) h12
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 2 ≤ w' "ell"; omega
    · show 0 < w' "w3"; omega
    · show 2 ≤ w' "modulus"; omega
    · show 2 ≤ w' "W3a" - 1 - w' "u2"; omega
    · show w' "W3b" - 1 - k2 < w' "W3b"; omega
    · show bandWidth w' ≤ w' "recBase" + (w' "W3a" - 3 - w' "u2") * w' "W3b" + w' "W3b" - 1 - k2 -
        (w' "cb" + k2 * bandWidth w')
      rw [hbw', hrb, hW3a, hu2, hW3b, hw'cb]; omega
    · show w' "dlogBase" ≤ w' "helpBase"; omega
    · show w' "helpBase" + 3 * (w' "ell" + 2) ≤ w' "addrBase"; omega
    · show w' "addrBase" + 2 * w' "w3" ≤ w' "ppBase"; omega
    · show w' "ppBase" + 2 ^ (2 * w' "w3") ≤ w' "dim"; rw [hpb, hw3, hdim]; omega
    · show w' "cb" + k2 * bandWidth w' + bandWidth w' ≤ w' "recTop"; rw [hbw', hw'cb, hrt]; omega
    · show w' "cb" + k2 * bandWidth w' + (w' "recBase" + (w' "W3a" - 3 - w' "u2") * w' "W3b" +
        w' "W3b" - 1 - k2 - (w' "cb" + k2 * bandWidth w')) < w' "recTop"
      rw [hbw', hrb, hW3a, hu2, hW3b, hw'cb, hrt]; omega
    · show w' "dlogBase" + 3 * (w' "W3a" - 1 - w' "u2" + 1) * w' "w3" ≤ w' "resBase"
      rw [hdl, hW3a, hu2, hw3, hres]; exact e13
    · show w' "resBase" + 3 * (w' "W3b" - 1 - k2 + 1) * w' "w3" ≤ w' "helpBase"
      rw [hres, hW3b, hw3, hhb]; exact e14
    · show w' "ppBase" + 2 ^ (2 * w' "w3") ≤ w' "top"; rw [hpb, hw3, htop]; omega
    · show w' "top" ≤ w' "cb" + k2 * bandWidth w'; rw [htop, hw'cb, hbw']; omega
    · show w' "recTop" ≤ w' "dim"; omega

/-- the whole half band fits, and every trip's slot lies above it -/
theorem half_geometry (v : String → Nat) (high : Bool) (hpos : 0 < v "W3b")
    (hreq : ∀ k2, k2 < v "W3b" → StepReq (trip v high k2)) :
    v "cb" + v "W3b" * bandWidth v ≤ v "dim" ∧
      ∀ k2, k2 < v "W3b" →
        v "cb" + v "W3b" * bandWidth v ≤ trip v high k2 "cb" + trip v high k2 "rOff" := by
  obtain ⟨n, hn⟩ : ∃ n, v "W3b" = n + 1 := ⟨v "W3b" - 1, by omega⟩
  have hlast := hreq n (by omega)
  have hbw : 0 < bandWidth v := bandWidth_pos v (by have := hlast.ell2; exact this)
  have hbt := hlast.band_top
  have hst := hlast.slot_above
  have hrd := hlast.rec_dim
  rw [trip_cb, bandWidth_trip, trip_recTop] at hbt
  rw [bandWidth_trip] at hst
  rw [trip_recTop, trip_dim] at hrd
  refine ⟨by rw [hn, Nat.succ_mul]; omega, ?_⟩
  intro k2 hk2
  have hk := (hreq k2 hk2).slot_above
  rw [bandWidth_trip] at hk
  have hmono : k2 * bandWidth v ≤ n * bandWidth v := Nat.mul_le_mul_right _ (by omega)
  rw [trip_cb, hn, Nat.succ_mul]
  cases high
  · rw [trip_rOff_false] at hst hk ⊢
    have hst' := add_le_of_le_sub _ _ _ hbw hst
    have hk' := add_le_of_le_sub _ _ _ hbw hk
    rw [Nat.add_sub_cancel' (by omega)]
    omega
  · rw [trip_rOff_true] at hst hk ⊢
    have hst' := add_le_of_le_sub _ _ _ hbw hst
    have hk' := add_le_of_le_sub _ _ _ hbw hk
    rw [Nat.add_sub_cancel' (by omega)]
    omega

/-- the trip's context: the step's five call-dependent formals bound to the trip's values -/
def tripCtx (c : Ctx) (v : String → Nat) (high : Bool) (k2 : Nat) : Ctx :=
  ((((c.withVar "j" ((trip v high k2 "j" : Nat) : ℂ)).withVar "k"
    ((trip v high k2 "k" : Nat) : ℂ)).withVar "tOff" ((trip v high k2 "tOff" : Nat) : ℂ)).withVar
    "rOff" ((trip v high k2 "rOff" : Nat) : ℂ)).withVar "cb" ((trip v high k2 "cb" : Nat) : ℂ)

theorem trip_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (high : Bool) (k2 : Nat) : ∀ s, (tripCtx c v high k2).lookupVar s = (trip v high k2 s : ℂ) := by
  intro s
  unfold tripCtx
  by_cases h5 : s = "cb"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar]
  by_cases h4 : s = "rOff"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar]
  by_cases h3 : s = "tOff"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar]
  by_cases h2 : s = "k"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar]
  by_cases h1 : s = "j"
  · subst s; simp [Ctx.withVar, Ctx.lookupVar]
  rw [trip_ne v high k2 s h1 h2 h3 h4 h5]
  simpa [Ctx.withVar, Ctx.lookupVar, h1, h2, h3, h4, h5, Ne.symm h1, Ne.symm h2, Ne.symm h3,
    Ne.symm h4, Ne.symm h5] using! hv s

/-! ## §5 The fold -/

/-- the record bands trips `k2, …, W3b - 1` have not consumed yet -/
def rest (v : String → Nat) (k2 : Nat) : List (Nat × Bool) :=
  zeroBandCells (v "cb" + k2 * bandWidth v) ((v "W3b" - k2) * bandWidth v)

/-- the loop invariant before trip `k2` -/
def state (v : String → Nat) (addr k2 : Nat) : List (Nat × Bool) :=
  addrC v addr ++ ppZ v ++ flagC v ++ carryZ v ++ rest v k2

theorem rest_split (v : String → Nat) (k2 : Nat) (hk2 : k2 < v "W3b") (p : Nat × Bool) :
    p ∈ rest v k2 ↔ p ∈ zeroBandCells (v "cb" + k2 * bandWidth v) (bandWidth v) ∨
      p ∈ rest v (k2 + 1) := by
  unfold rest
  have h1 : (v "W3b" - k2) * bandWidth v = bandWidth v + (v "W3b" - (k2 + 1)) * bandWidth v := by
    rw [show v "W3b" - k2 = (v "W3b" - (k2 + 1)) + 1 by omega, Nat.succ_mul]; omega
  have h2 : v "cb" + k2 * bandWidth v + bandWidth v = v "cb" + (k2 + 1) * bandWidth v := by
    rw [Nat.succ_mul]; omega
  rw [h1, mem_zeroBand_add, h2]

theorem rest_lt (v : String → Nat) (k2 : Nat) (hk2 : k2 ≤ v "W3b") (p : Nat × Bool)
    (hp : p ∈ rest v k2) : v "cb" + k2 * bandWidth v ≤ p.1 ∧
      p.1 < v "cb" + v "W3b" * bandWidth v := by
  obtain ⟨i, hi, rfl⟩ := (mem_zeroBandCells _ _ _).mp hp
  have : k2 * bandWidth v + (v "W3b" - k2) * bandWidth v = v "W3b" * bandWidth v := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hk2]
  dsimp only
  omega


/-! ## §6 The parsed row -/

/-- the half's record band -/
def recBand : Band :=
  .range .q (.var "cb") ((SExpr.var "cb").add ((SExpr.var "W3b").mul widthE))

/-- the parsed `assumes` of either half -/
def rowInput : Writer :=
  ((((Writer.ketE (.var "addr") addrBand).tensor (.ketConst false HoareLoop3StepWriters.productBand)).tensor
    (.ketConst false carryBand)).tensor (.ketConst false flagBand)).tensor (.ketConst false recBand)

theorem unit_shape (high : Bool) : (row high).unit = name high := by
  cases high <;> rfl

section writers
variable (f : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
include hv

theorem rec_cells : writerCells gDefs f c (.ketConst false recBand) =
    zeroBandCells (v "cb") (v "W3b" * bandWidth v) := by
  have vv (s : String) := valN_var gDefs f c s (v s) (hv s)
  unfold recBand
  rw [HoareLoop1Contract.range_zero f c _ _ (v "cb") (v "cb" + v "W3b" * bandWidth v) (vv "cb")
    (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b")
      (HoareUnloop3StepCells.width_value f c v hv))), Nat.add_sub_cancel_left]

theorem input_cells : writerCells gDefs f c rowInput =
    addrC v (v "addr") ++ ppZ v ++ carryZ v ++ flagC v ++
      zeroBandCells (v "cb") (v "W3b" * bandWidth v) := by
  simp only [rowInput, writerCells_tensor, HoareUnloop3StepCells.addr_cells f c v hv,
    HoareUnloop3StepCells.pp_cells f c v hv, HoareUnloop3StepCells.carry_cells f c v hv,
    HoareUnloop3StepCells.flag_cells f c v hv, rec_cells f c v hv]

end writers


#verify_clean block_req

end FormalRV.Audit.Gidney2025.HoareUnloop3HalfCells
