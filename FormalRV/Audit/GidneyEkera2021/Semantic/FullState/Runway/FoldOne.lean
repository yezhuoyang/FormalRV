import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.InsertRunway
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwMath

/-!
# `geFoldOne` and `geUnfoldOne` from their callees' rows

This module parses `geFoldOne` and `geUnfoldOne` from `GE2021.prog` (`rwFold1`, `rwUnfold1`) and
proves their rows from their callees' rows only. The fold swaps a fresh carry cell into the bit
above the target's low band, adds a copy of the runway into the low band with one carry
(`relocAdder` on `cm + 1` bits), uncopies and swaps the carry back out: the low band holds
`(low + runway) mod 2^cm` and the carry cell the carry (`fold_word`, `fold_action`). The unfold
complements the same `cm + 1` bits around the add, which subtracts (`unfold_word`, `unfold_action`);
the rows are `fold_parsedCall` and `unfold_parsedCall`, with their actions `fold_rowAction` and
`unfold_rowAction`.
-/

set_option autoImplicit false

/-! ## `geFoldOne` and `geUnfoldOne` from their callees' rows only

The fold swaps a fresh carry cell into the bit above the target's low band, adds a copy of the
runway into the low band with one carry (`relocAdder` on `cm + 1` bits), uncopies and swaps
the carry back out: the low band holds `(low + runway) mod 2^cm`, the carry cell the carry.
The unfold complements the same `cm + 1` bits around the add, which subtracts. -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
qparmspec_def rwFold1 from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geFoldOne"
qparmspec_def rwUnfold1 from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "geUnfoldOne"

/-! ### Single-bit swaps as two writes -/

theorem testBit_bitN_zero (w q : Nat) : (bitN w q).testBit 0 = w.testBit q := by
  unfold bitN; cases w.testBit q <;> rfl

theorem swap1_eq {a b : Nat} (hab : a ≠ b) (w : Nat) :
    swapRegSN w a 1 b 1 1 = setRegN (setRegN w a 1 (bitN w b)) b 1 (bitN w a) := by
  apply Nat.eq_of_testBit_eq; intro q
  rw [testBit_swap1 hab, testBit_setRegN, testBit_setRegN]
  by_cases hqa : q = a
  · subst hqa
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self,
    testBit_bitN_zero]
  · rw [ite_eq_right hqa]
    by_cases hqb : q = b
    · subst hqb; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self, testBit_bitN_zero]
    · rw [ite_eq_right hqb, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem bitN_setRegN_at {w b v : Nat} : bitN (setRegN w b 1 v) b = v % 2 := by
  unfold bitN
  rw [testBit_setRegN, ite_eq_left (show b ≤ b ∧ b < b + 1 by omega), Nat.sub_self]
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;>
    simp [Nat.testBit_zero, h]

/-- the admitted fold input: carry cell and work band clear -/
def foldZ0N (cm zP add z : Nat) : Nat := setRegN (setRegN z zP 1 0) add (cm + 2) 0

/-- the fold's output: low band and carry hold the sum of low band and runway -/
def foldOutN (cm rB acc zP add z : Nat) : Nat :=
  setRegN (setRegN (foldZ0N cm zP add z) acc cm
    ((getRegN z acc cm + getRegN z rB cm) % 2 ^ cm)) zP 1
      ((getRegN z acc cm + getRegN z rB cm) >>> cm)

structure FoldGeom (dim cm rB acc zP add : Nat) : Prop where
  hcm : 0 < cm
  hra : rB + cm ≤ acc
  haz : acc + cm + 1 ≤ zP
  hzd : zP < add
  hfit : add + cm + 2 ≤ dim

/-- a clear bit just above a band leaves the band's value -/
theorem getRegN_setRegN_top0 (w a m : Nat) :
    getRegN (setRegN w (a + m) 1 0) a (m + 1) = getRegN w a m := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_getRegN, testBit_setRegN, testBit_getRegN]
  by_cases hj : j < m
  · rw [ite_eq_right (by omega)]; simp [hj, show j < m + 1 by omega]
  · by_cases hjm : j = m
    · subst hjm; rw [ite_eq_left (by omega)]; simp
    · simp [hj, show ¬ j < m + 1 by omega]

theorem bitN_of_lt_two_pow_succ {S cm : Nat} (hS : S < 2 ^ (cm + 1)) :
    bitN (setRegN 0 0 (cm + 1) S) cm = S >>> cm := by
  unfold bitN
  rw [testBit_setRegN, ite_eq_left (show 0 ≤ cm ∧ cm < 0 + (cm + 1) by omega), Nat.sub_zero]
  have hlt : S >>> cm < 2 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hS)
  have hb : S.testBit cm = decide (S >>> cm % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have h01 : S >>> cm = 0 ∨ S >>> cm = 1 := by
    generalize S >>> cm = s at hlt ⊢; omega
  rcases h01 with h | h <;> simp [hb, h]

/-- the fold's five words compose to its output -/
theorem fold_word {dim cm rB acc zP add : Nat} (G : FoldGeom dim cm rB acc zP add) (z : Nat) :
    let w1 := swapRegSN (foldZ0N cm zP add z) (acc + cm) 1 zP 1 1
    let w2 := xorRegSN w1 add 1 cm (getRegSN w1 rB 1 cm)
    let w3 := addN (cm + 1) acc add (setRegN w2 (add + (cm + 1)) 1 0)
    let w4 := xorRegSN w3 add 1 cm (getRegSN w3 rB 1 cm)
    swapRegSN w4 (acc + cm) 1 zP 1 1 = foldOutN cm rB acc zP add z := by
  intro w1 w2 w3 w4
  have hcm := G.hcm; have hra := G.hra; have haz := G.haz; have hzd := G.hzd
  set l := getRegN z acc cm with hl
  set r := getRegN z rB cm with hr
  set Z0 := foldZ0N cm zP add z with hZ0
  have hl_lt : l < 2 ^ cm := getRegN_lt _ _ _
  have hr_lt : r < 2 ^ cm := getRegN_lt _ _ _
  have hS : l + r < 2 ^ (cm + 1) := by rw [pow_succ]; omega
  have z0zp : bitN Z0 zP = 0 := by
    rw [hZ0, foldZ0N, bitN_setRegN_off (Or.inl hzd), bitN_setRegN_at]
  have z0b : bitN Z0 (acc + cm) = bitN z (acc + cm) := by
    rw [hZ0, foldZ0N, bitN_setRegN_off (Or.inl (by omega)), bitN_setRegN_off (Or.inl (by omega))]
  have g0l : getRegN Z0 acc cm = l := by
    rw [hZ0, foldZ0N, getRegN_setRegN_off (Or.inl (by omega)),
      getRegN_setRegN_off (Or.inl (by omega))]
  have g0r : getRegN Z0 rB cm = r := by
    rw [hZ0, foldZ0N, getRegN_setRegN_off (Or.inl (by omega)),
      getRegN_setRegN_off (Or.inl (by omega))]
  have g0a : getRegN Z0 add (cm + 2) = 0 := by
    rw [hZ0, foldZ0N, getRegN_setRegN_same, Nat.zero_mod]
  have e1 : w1 = setRegN (setRegN Z0 (acc + cm) 1 0) zP 1 (bitN z (acc + cm)) := by
    simp only [w1]; rw [swap1_eq (by omega), z0zp, z0b]
  have g1r : getRegN w1 rB cm = r := by
    rw [e1, getRegN_setRegN_off (Or.inl (by omega)), getRegN_setRegN_off (Or.inl (by omega)),
      g0r]
  have g1a : getRegN w1 add (cm + 2) = 0 := by
    rw [e1, getRegN_setRegN_off (Or.inr (by omega)), getRegN_setRegN_off (Or.inr (by omega)),
      g0a]
  have g1a' : getRegN w1 add cm = 0 := by
    have : getRegN w1 add cm = getRegN w1 add (cm + 2) % 2 ^ cm := by
      unfold getRegN; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    rw [this, g1a, Nat.zero_mod]
  have e2 : w2 = setRegN w1 add cm r := by
    simp only [w2]; rw [getRegSN_one, xorRegSN_one, g1r, xorRegN_of_zero g1a']
  have hcarry : setRegN w2 (add + (cm + 1)) 1 0 = w2 := by
    apply setRegN_eq_self
    rw [e2, getRegN_setRegN_off (Or.inr (by omega)), e1, getRegN_setRegN_off (Or.inr (by omega)),
      getRegN_setRegN_off (Or.inr (by omega)), hZ0, foldZ0N,
      getRegN_setRegN_zero_sub ⟨by omega, by omega⟩, Nat.zero_mod]
  have g2l : getRegN w2 acc (cm + 1) = l := by
    rw [e2, getRegN_setRegN_off (Or.inl (by omega)), e1, getRegN_setRegN_off (Or.inl (by omega)),
      getRegN_setRegN_top0, g0l]
  have g2a : getRegN w2 add (cm + 1) = r := by
    rw [e2]
    apply getRegN_setRegN_low (by omega) hr_lt
    have : getRegN w1 add (cm + 1) = getRegN w1 add (cm + 2) % 2 ^ (cm + 1) := by
      unfold getRegN; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    rw [this, g1a, Nat.zero_mod]
  have e3 : w3 = setRegN w2 acc (cm + 1) (l + r) := by
    simp only [w3]; rw [hcarry]; unfold addN; rw [g2l, g2a]
  have g3r : getRegN w3 rB cm = r := by
    rw [e3, getRegN_setRegN_off (Or.inl (by omega)), e2, getRegN_setRegN_off (Or.inl (by omega)),
      g1r]
  have g3a : getRegN w3 add cm = r := by
    rw [e3, getRegN_setRegN_off (Or.inr (by omega)), e2, getRegN_setRegN_same,
      Nat.mod_eq_of_lt hr_lt]
  have e4 : w4 = setRegN w3 add cm 0 := by
    simp only [w4]; rw [getRegSN_one, xorRegSN_one, g3r]; unfold xorRegN
    rw [g3a, show Nat.xor r r = 0 from Nat.xor_self r]
  have b4z : bitN w4 zP = bitN z (acc + cm) := by
    rw [e4, bitN_setRegN_off (Or.inl hzd), e3, bitN_setRegN_off (Or.inr (by omega)), e2,
      bitN_setRegN_off (Or.inl hzd), e1, bitN_setRegN_at]
    unfold bitN; cases z.testBit (acc + cm) <;> rfl
  have b4c : bitN w4 (acc + cm) = (l + r) >>> cm := by
    rw [e4, bitN_setRegN_off (Or.inl (by omega)), e3]
    unfold bitN
    rw [testBit_setRegN, ite_eq_left (show acc ≤ acc + cm ∧ acc + cm < acc + (cm + 1) by omega),
      show acc + cm - acc = cm by omega]
    have hlt : (l + r) >>> cm < 2 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hS)
    have hb : (l + r).testBit cm = decide ((l + r) >>> cm % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    have h01 : (l + r) >>> cm = 0 ∨ (l + r) >>> cm = 1 := by
      generalize (l + r) >>> cm = s at hlt ⊢; omega
    rcases h01 with h | h <;> simp [hb, h]
  rw [swap1_eq (by omega), b4z, b4c]
  apply Nat.eq_of_testBit_eq; intro q
  unfold foldOutN
  rw [e4, e3, e2, e1]
  simp only [testBit_setRegN]
  rw [← hZ0]
  by_cases hq1 : q = zP
  · subst hq1; simp only [show q ≤ q ∧ q < q + 1 by omega, and_self, ite_true, hl, hr]
  by_cases hq2 : q = acc + cm
  · subst hq2
    simp only [and_self, show ¬(acc ≤ acc + cm ∧ acc + cm < acc + cm) by omega, ite_false,
      show ¬(zP ≤ acc + cm ∧ acc + cm < zP + 1) by omega,
      show acc + cm ≤ acc + cm ∧ acc + cm < acc + cm + 1 by omega, ite_true, Nat.sub_self,
      testBit_bitN_zero]
    rw [hZ0, foldZ0N, testBit_setRegN,
      ite_eq_right (show ¬(add ≤ acc + cm ∧ acc + cm < add + (cm + 2)) by omega), testBit_setRegN,
      ite_eq_right (show ¬(zP ≤ acc + cm ∧ acc + cm < zP + 1) by omega)]
  by_cases hq3 : acc ≤ q ∧ q < acc + cm
  · simp only [and_self, show ¬(zP ≤ q ∧ q < zP + 1) by omega, ite_false, hq3, ite_true,
      show ¬(acc + cm ≤ q ∧ q < acc + cm + 1) by omega,
      show ¬(add ≤ q ∧ q < add + cm) by omega,
      show acc ≤ q ∧ q < acc + (cm + 1) by omega, Nat.testBit_mod_two_pow,
      decide_eq_true (show q - acc < cm by omega), Bool.true_and, hl, hr]
  by_cases hq4 : add ≤ q ∧ q < add + cm
  · simp only [and_self, show ¬(zP ≤ q ∧ q < zP + 1) by omega, ite_false,
      show ¬(acc + cm ≤ q ∧ q < acc + cm + 1) by omega, hq4, ite_true, Nat.zero_testBit, hq3]
    rw [hZ0, foldZ0N, testBit_setRegN, ite_eq_left (by omega)]; simp
  · simp only [show ¬(zP ≤ q ∧ q < zP + 1) by omega, ite_false,
      show ¬(acc + cm ≤ q ∧ q < acc + cm + 1) by omega, hq4, hq3,
      show ¬(acc ≤ q ∧ q < acc + (cm + 1)) by omega]

/-! ### The fold row -/

def fP : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", .var "zPos", .lit 1, .lit 0], .var "addBase",
    (SExpr.var "cm").add (.lit 2), .lit 0]

def fSum : SExpr :=
  (SExpr.app "getReg" [.var "z", .var "accBase", .var "cm"]).add
    (.app "getReg" [.var "z", .var "rBase", .var "cm"])

def fQ : SExpr :=
  .app "setReg" [.app "setReg" [fP, .var "accBase", .var "cm",
    SExpr.mod fSum ((SExpr.lit 2).pow (.var "cm"))], .var "zPos", .lit 1,
    SExpr.shr fSum (.var "cm")]

theorem f_binders : rwFold1.binders = [("α", none)] := rfl
theorem f_assumes : rwFold1.assumes = some { ket := fullKet fP } := rfl
theorem f_ensures : rwFold1.ensures = some { ket := fullKet fQ } := rfl

abbrev foldBinds (dim cm rB acc zP add : Nat) : List (String × Nat) :=
  [("dim", dim), ("cm", cm), ("rBase", rB), ("accBase", acc), ("zPos", zP), ("addBase", add)]

structure FoldLk (cc : Ctx) (cm rB acc zP add : Nat) : Prop where
  cm : cc.lookupVar "cm" = (cm : ℂ)
  rB : cc.lookupVar "rBase" = (rB : ℂ)
  acc : cc.lookupVar "accBase" = (acc : ℂ)
  zP : cc.lookupVar "zPos" = (zP : ℂ)
  add : cc.lookupVar "addBase" = (add : ℂ)

theorem foldLk_of {c : Ctx} {xs : List (String × Nat)} {cm rB acc zP add : Nat}
    (hc : Binds c xs) (h1 : ("cm", cm) ∈ xs) (h2 : ("rBase", rB) ∈ xs)
    (h3 : ("accBase", acc) ∈ xs) (h4 : ("zPos", zP) ∈ xs) (h5 : ("addBase", add) ∈ xs) :
    FoldLk c cm rB acc zP add :=
  ⟨hc.get _ _ h1, hc.get _ _ h2, hc.get _ _ h3, hc.get _ _ h4, hc.get _ _ h5⟩

theorem foldLk_w {c : Ctx} {dim cm rB acc zP add : Nat}
    (hc : Binds c (foldBinds dim cm rB acc zP add)) (g : Nat → ℂ) (z : Nat) :
    FoldLk ((ampCtx c g).withVar "z" (z : ℂ)) cm rB acc zP add :=
  foldLk_of (hc.word (by simp) g z) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem fP_value (F : Nat) (cc : Ctx) {z cm rB acc zP add : Nat} (h : FoldLk cc cm rB acc zP add)
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 2) cc fP = (foldZ0N cm zP add z : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 1) cc _ _ _ _ _ add (cm + 2) 0
    (setReg_value newDefs new_setReg_lookup F cc _ _ _ _ z zP 1 0 (valN_var _ _ _ _ _ hz)
      (valN_var _ _ _ _ _ h.zP) (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ h.add) (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.cm)
      (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _)

theorem fSum_value (F : Nat) (cc : Ctx) {z cm rB acc zP add : Nat}
    (h : FoldLk cc cm rB acc zP add) (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc fSum = ((getRegN z acc cm + getRegN z rB cm : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _
    (getReg_value newDefs new_getReg_lookup F cc _ _ _ z acc cm (valN_var _ _ _ _ _ hz)
      (valN_var _ _ _ _ _ h.acc) (valN_var _ _ _ _ _ h.cm))
    (getReg_value newDefs new_getReg_lookup F cc _ _ _ z rB cm (valN_var _ _ _ _ _ hz)
      (valN_var _ _ _ _ _ h.rB) (valN_var _ _ _ _ _ h.cm))

theorem fQ_value (F : Nat) (cc : Ctx) {z cm rB acc zP add : Nat}
    (h : FoldLk cc cm rB acc zP add) (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc fQ = (foldOutN cm rB acc zP add z : ℂ) := by
  have hs := fun G ↦ fSum_value G cc h hz
  have e := setReg_value newDefs new_setReg_lookup (F + 3) cc _ _ _ _ _ zP 1 _
    (setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ _ acc cm _
      (fP_value F cc h hz) (valN_var _ _ _ _ _ h.acc) (valN_var _ _ _ _ _ h.cm)
      (valN_mod _ _ _ _ _ _ _ (hs (F + 1))
        (valN_pow _ _ _ _ _ 2 cm (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.cm))
        (Nat.two_pow_pos cm)))
    (valN_var _ _ _ _ _ h.zP) (evalF_lit_any _ _ _ _)
    (valN_shr _ _ _ _ _ _ cm (hs (F + 2)) (valN_var _ _ _ _ _ h.cm))
  unfold fQ foldOutN
  rw [Nat.shiftRight_eq_div_pow]
  exact e

theorem fold_geom (F : Nat) (c : Ctx) {dim cm rB acc zP add : Nat}
    (hc : Binds c (foldBinds dim cm rB acc zP add))
    (hr : SProp'.holds newDefs F c rwFold1.requires) : FoldGeom dim cm rB acc zP add := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vc := v _ _ (hc.get "cm" cm)
  have vr := v _ _ (hc.get "rBase" rB)
  have va := v _ _ (hc.get "accBase" acc)
  have vz := v _ _ (hc.get "zPos" zP)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc h1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vc) va h2,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vc)
      (evalF_lit_any _ _ _ _)) vz h3,
    lt_of_holds _ _ _ _ _ _ _ vz vd h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vc)
      (evalF_lit_any _ _ _ _)) vm h5⟩

theorem fold_req (F : Nat) (c : Ctx) {dim cm rB acc zP add : Nat}
    (hc : Binds c (foldBinds dim cm rB acc zP add)) (G : FoldGeom dim cm rB acc zP add) :
    SProp'.holds newDefs F c rwFold1.requires := by
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) ↦ valN_var newDefs F c s x hs
  have vc := v _ _ (hc.get "cm" cm)
  have vr := v _ _ (hc.get "rBase" rB)
  have va := v _ _ (hc.get "accBase" acc)
  have vz := v _ _ (hc.get "zPos" zP)
  have vd := v _ _ (hc.get "addBase" add)
  have vm := v _ _ (hc.get "dim" dim)
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vc G.hcm,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vr vc) va G.hra,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ va vc)
      (evalF_lit_any _ _ _ _)) vz G.haz,
    holds_lt _ _ _ _ _ _ _ vz vd G.hzd,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vd vc)
      (evalF_lit_any _ _ _ _)) vm G.hfit⟩

/-- the fold's five callees compose to its output -/
theorem fold_action {dim cm rB acc zP add : Nat} (G : FoldGeom dim cm rB acc zP add)
    {C₁ C₂ C₃ C₄ C₅ : BaseCom dim}
    (p1 : PairAction C₁ id (fun z ↦ word dim (swapRegSN z (acc + cm) 1 zP 1 1)))
    (p2 : PairAction C₂ id (fun z ↦ word dim (xorRegSN z add 1 cm (getRegSN z rB 1 cm))))
    (p3 : PairAction C₃ (fun z ↦ setRegN z (add + (cm + 1)) 1 0)
      (fun z ↦ word dim (addN (cm + 1) acc add (setRegN z (add + (cm + 1)) 1 0))))
    (p4 : PairAction C₄ id (fun z ↦ word dim (xorRegSN z add 1 cm (getRegSN z rB 1 cm))))
    (p5 : PairAction C₅ id (fun z ↦ word dim (swapRegSN z (acc + cm) 1 zP 1 1))) :
    PairAction (Com.useq C₁ (Com.useq C₂ (Com.useq C₃ (Com.useq C₄ C₅))))
      (fun z ↦ foldZ0N cm zP add z) (fun z ↦ word dim (foldOutN cm rB acc zP add z)) := by
  have hcm := G.hcm; have hra := G.hra; have haz := G.haz; have hzd := G.hzd
  have hfit := G.hfit
  let W0 := fun z ↦ foldZ0N cm zP add z
  let W1 := fun z ↦ swapRegSN (W0 z) (acc + cm) 1 zP 1 1
  let W2 := fun z ↦ xorRegSN (W1 z) add 1 cm (getRegSN (W1 z) rB 1 cm)
  let W3 := fun z ↦ addN (cm + 1) acc add (setRegN (W2 z) (add + (cm + 1)) 1 0)
  let W4 := fun z ↦ xorRegSN (W3 z) add 1 cm (getRegSN (W3 z) rB 1 cm)
  have hsw : ∀ w, w < 2 ^ dim → swapRegSN w (acc + cm) 1 zP 1 1 < 2 ^ dim := fun w hw ↦
    swapRegSN_lt_one (by omega) (by omega) hw
  have hs : ∀ w, w < 2 ^ dim → xorRegSN w add 1 cm (getRegSN w rB 1 cm) < 2 ^ dim :=
    fun w hw ↦ xorRegSN_lt (by omega) hw (fun i hi ↦ by omega)
  have ha : ∀ w, w < 2 ^ dim →
      addN (cm + 1) acc add (setRegN w (add + (cm + 1)) 1 0) < 2 ^ dim :=
    fun w hw ↦ by unfold addN; exact setRegN_lt (setRegN_lt hw (by omega)) (by omega)
  have b0 : ∀ z, z < 2 ^ dim → W0 z < 2 ^ dim := fun z hz ↦ by
    show foldZ0N cm zP add z < 2 ^ dim
    unfold foldZ0N; exact setRegN_lt (setRegN_lt hz (by omega)) (by omega)
  have b1 : ∀ z, z < 2 ^ dim → W1 z < 2 ^ dim := fun z hz ↦ hsw _ (b0 z hz)
  have b2 : ∀ z, z < 2 ^ dim → W2 z < 2 ^ dim := fun z hz ↦ hs _ (b1 z hz)
  have b3 : ∀ z, z < 2 ^ dim → W3 z < 2 ^ dim := fun z hz ↦ ha _ (b2 z hz)
  have b4 : ∀ z, z < 2 ^ dim → W4 z < 2 ^ dim := fun z hz ↦ hs _ (b3 z hz)
  have hc2 : ∀ z, setRegN (W2 z) (add + (cm + 1)) 1 0 = W2 z := fun z ↦ by
    apply setRegN_eq_self
    show getRegN (xorRegSN (W1 z) add 1 cm (getRegSN (W1 z) rB 1 cm)) (add + (cm + 1)) 1 = _
    rw [xorRegSN_one]; unfold xorRegN
    rw [getRegN_setRegN_off (Or.inr (by omega))]
    show getRegN (swapRegSN (foldZ0N cm zP add z) (acc + cm) 1 zP 1 1) (add + (cm + 1)) 1 = _
    rw [swap1_eq (by omega), getRegN_setRegN_off (Or.inr (by omega)),
      getRegN_setRegN_off (Or.inr (by omega)), foldZ0N,
      getRegN_setRegN_zero_sub ⟨by omega, by omega⟩, Nat.zero_mod]
  have q1 : PairAction C₁ W0 (fun z ↦ word dim (W1 z)) := p1.pre W0 b0
  have q2 : PairAction C₂ W1 (fun z ↦ word dim (setRegN (W2 z) (add + (cm + 1)) 1 0)) :=
    (p2.precomp W1 b1).congr (fun z _ ↦ by rw [hc2])
  have q3 : PairAction C₃ (fun z ↦ setRegN (W2 z) (add + (cm + 1)) 1 0)
      (fun z ↦ word dim (W3 z)) := p3.precomp W2 b2
  have q4 : PairAction C₄ W3 (fun z ↦ word dim (W4 z)) := p4.precomp W3 b3
  have q5 : PairAction C₅ W4 (fun z ↦ word dim (swapRegSN (W4 z) (acc + cm) 1 zP 1 1)) :=
    p5.precomp W4 b4
  refine (q1.then (q2.then (q3.then (q4.then q5)))).congr (fun z _ ↦ ?_)
  show word dim (swapRegSN (W4 z) (acc + cm) 1 zP 1 1) = _
  rw [fold_word G z]

/-- **`geFoldOne` from its five calls' rows.** -/
theorem fold_parsedCall (F dim cm rB acc zP add : Nat) (c : Ctx)
    (hc : Binds c (foldBinds dim cm rB acc zP add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 13) env
        (Circ.call "geFoldOne" [GExpr.lit cm, GExpr.lit rB, GExpr.lit acc, GExpr.lit zP,
          GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwFold1 newDefs (F + 4) c dim C := by
  have hs : Binds (bindCtx c (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase" dim 1 1
      (acc + cm) 1 zP)) (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase" dim 1 1
      (acc + cm) 1 zP) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (ccBinds dim cm 1 rB 1 add)) (ccBinds dim cm 1 rB 1 add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := (sw_parsedCall (F + 5) dim 1 (acc + cm) 1 zP 1 _ hs aenv env venv)
  obtain ⟨C₂, hl₂, hr₂⟩ := (cc_parsedCall F (F + 7) dim cm 1 rB 1 add _ h2 aenv env venv)
  obtain ⟨C₃, hl₃, hr₃⟩ := (adder_parsedCall F dim (cm + 1) acc add _ (chainCtx_bind c dim (cm + 1)
      acc add) aenv env
      venv)
  obtain ⟨C₄, hl₄, hr₄⟩ := (cc_parsedCall F (F + 5) dim cm 1 rB 1 add _ h2 aenv env venv)
  obtain ⟨C₅, hl₅, hr₅⟩ := (sw_parsedCall (F + 2) dim 1 (acc + cm) 1 zP 1 _ hs aenv env venv)
  refine ⟨Com.useq C₁ (Com.useq C₂ (Com.useq C₃ (Com.useq C₄ C₅))), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 13) env
        (Circ.call "geFoldOne" [GExpr.lit cm, GExpr.lit rB, GExpr.lit acc, GExpr.lit zP,
          GExpr.lit add] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 5 + 6) env
            (Circ.call "accYSwapG" [GExpr.lit 1, GExpr.lit (acc + cm), GExpr.lit 1, GExpr.lit zP,
              GExpr.lit 1] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 7 + 3) env
              (Circ.call "cxCascade" [GExpr.lit cm, GExpr.lit 1, GExpr.lit rB, GExpr.lit 1,
                GExpr.lit add] MapExpr.idM))
            (Circ.seq
              (elabAt geGadgets aenv (F + 9) env
                (Circ.call "relocAdder" [GExpr.lit (cm + 1), GExpr.lit acc, GExpr.lit add]
                  MapExpr.idM))
              (Circ.seq
                (elabAt geGadgets aenv (F + 5 + 3) env
                  (Circ.call "cxCascade" [GExpr.lit cm, GExpr.lit 1, GExpr.lit rB, GExpr.lit 1,
                    GExpr.lit add] MapExpr.idM))
                (elabAt geGadgets aenv (F + 2 + 6) env
                  (Circ.call "accYSwapG" [GExpr.lit 1, GExpr.lit (acc + cm), GExpr.lit 1,
                    GExpr.lit zP, GExpr.lit 1] MapExpr.idM))))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂
      (toBaseCom_seq aenv venv 0 _ _ _ _ hl₃ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₄ hl₅)))
  · apply block_of_pairActionR rwFold1 newDefs (F + 4) dim c _ fP _
      (fun z ↦ foldZ0N cm zP add z) (fun z ↦ word dim (foldOutN cm rB acc zP add z))
      f_binders f_assumes f_ensures (hc.get "dim" dim)
      (fun g _ z ↦ fP_value (F + 2) _ (foldLk_w hc g z) (wordVar c g z))
      (fun g _ ↦ fullKet_out1 newDefs (F + 4) dim c fQ _ (hc.get "dim" dim) g (fun z ↦
        fQ_value F _ (foldLk_w hc g z) (wordVar c g z)))
      (fun g _ ↦ fullKet_wires newDefs (F + 4) dim _ fQ (hc.get "dim" dim))
    intro g hreq
    have G := fold_geom _ _ (hc.amp g) hreq
    have hcm := G.hcm; have hra := G.hra; have haz := G.haz; have hzd := G.hzd
    have hfit := G.hfit
    have SG : StridedGeom dim cm rB 1 add 1 :=
      ⟨by omega, by omega, fun i hi ↦ ⟨by omega, by omega⟩, fun i j hi hj ↦ by omega⟩
    have WG : StridedGeom dim 1 (acc + cm) 1 zP 1 :=
      ⟨one_pos, one_pos, fun i hi ↦ ⟨by omega, by omega⟩, fun i j hi hj ↦ by omega⟩
    exact fold_action G
      (sw_rowAction (F + 5) dim 1 (acc + cm) 1 zP 1 _ hs WG C₁ hr₁)
      (cc_rowAction F dim cm 1 rB 1 add _ h2 SG C₂ hr₂)
      (adder_rowAction F dim (cm + 1) acc add _ (chainCtx_bind c dim (cm + 1) acc add)
        ⟨by omega, by omega, by omega⟩ C₃ hr₃)
      (cc_rowAction F dim cm 1 rB 1 add _ h2 SG C₄ hr₄)
      (sw_rowAction (F + 2) dim 1 (acc + cm) 1 zP 1 _ hs WG C₅ hr₅)

theorem fold_rowAction (F dim cm rB acc zP add : Nat) (c : Ctx)
    (hc : Binds c (foldBinds dim cm rB acc zP add)) (G : FoldGeom dim cm rB acc zP add)
    (C : BaseCom dim) (hrow : Block rwFold1 newDefs (F + 4) c dim C) :
    PairAction C (fun z ↦ foldZ0N cm zP add z) (fun z ↦ word dim (foldOutN cm rB acc zP add z)) :=
  pairAction_of_blockR rwFold1 newDefs (F + 4) dim c C fP _ _ _ f_binders f_assumes f_ensures
    (hc.get "dim" dim)
    (fun g _ z ↦ fP_value (F + 2) _ (foldLk_w hc g z) (wordVar c g z))
    (fun g _ ↦ fullKet_out1 newDefs (F + 4) dim c fQ _ (hc.get "dim" dim) g (fun z ↦
      fQ_value F _ (foldLk_w hc g z) (wordVar c g z)))
    (fun g _ ↦ fullKet_wires newDefs (F + 4) dim _ fQ (hc.get "dim" dim))
    (fun g ↦ fold_req _ _ (hc.amp g) G) hrow

/-! ### The unfold row -/

/-- a bit written just above a band extends the band's value by that bit -/
theorem getRegN_setRegN_top (w a m v : Nat) :
    getRegN (setRegN w (a + m) 1 v) a (m + 1) = getRegN w a m + 2 ^ m * (v % 2) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_getRegN, testBit_setRegN, Shared.Runway.testBit_lo_hi (getRegN_lt w a m),
      testBit_getRegN]
  by_cases hj : j < m
  · rw [ite_eq_right (show ¬(a + m ≤ a + j ∧ a + j < a + m + 1) by omega), ite_eq_left hj]
    simp [hj, show j < m + 1 by omega]
  · rw [ite_eq_right hj]
    by_cases hjm : j = m
    · subst hjm
      rw [ite_eq_left (show a + j ≤ a + j ∧ a + j < a + j + 1 by omega), Nat.sub_self, Nat.sub_self]
      simp [Nat.testBit_zero]
    · rw [ite_eq_right (show ¬(a + m ≤ a + j ∧ a + j < a + m + 1) by omega)]
      have h2 : v % 2 < 2 ^ (j - m) := lt_of_lt_of_le (Nat.mod_lt _ (by omega))
        (by
          have : 2 ^ 1 ≤ 2 ^ (j - m) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this)
      rw [Nat.testBit_eq_false_of_lt h2]
      simp [show ¬ j < m + 1 by omega]

/-- the unfold's output: the low band and carry lose the runway, modulo `2^(cm+1)` -/
def unfoldDN (cm rB acc zP z : Nat) : Nat :=
  (getRegN z acc cm + 2 ^ cm * bitN z zP + 2 ^ (cm + 1) * getRegN z rB cm - getRegN z rB cm)
    % 2 ^ (cm + 1)

def unfoldOutN (cm rB acc zP add z : Nat) : Nat :=
  setRegN (setRegN (setRegN z add (cm + 2) 0) acc cm (unfoldDN cm rB acc zP z % 2 ^ cm)) zP 1
    (unfoldDN cm rB acc zP z >>> cm)

/-- the unfold's seven words compose to its output -/
theorem unfold_word {dim cm rB acc zP add : Nat} (G : FoldGeom dim cm rB acc zP add) (z : Nat) :
    let u0 := setRegN z add (cm + 2) 0
    let w1 := swapRegSN u0 (acc + cm) 1 zP 1 1
    let w2 := xorRegN w1 acc (cm + 1) (2 ^ (cm + 1) - 1)
    let w3 := xorRegSN w2 add 1 cm (getRegSN w2 rB 1 cm)
    let w4 := addN (cm + 1) acc add (setRegN w3 (add + (cm + 1)) 1 0)
    let w5 := xorRegSN w4 add 1 cm (getRegSN w4 rB 1 cm)
    let w6 := xorRegN w5 acc (cm + 1) (2 ^ (cm + 1) - 1)
    swapRegSN w6 (acc + cm) 1 zP 1 1 = unfoldOutN cm rB acc zP add z := by
  intro u0 w1 w2 w3 w4 w5 w6
  have hcm := G.hcm; have hra := G.hra; have haz := G.haz; have hzd := G.hzd
  set l := getRegN z acc cm with hl
  set r := getRegN z rB cm with hr
  set cz := bitN z zP with hcz
  set b := bitN z (acc + cm) with hb
  set M := 2 ^ (cm + 1) with hM
  have hl_lt : l < 2 ^ cm := getRegN_lt _ _ _
  have hr_lt : r < 2 ^ cm := getRegN_lt _ _ _
  have hcz2 : cz < 2 := bitN_lt_two _ _
  have hMpos : 0 < M := Nat.two_pow_pos _
  have hM2 : M = 2 * 2 ^ cm := by rw [hM, pow_succ, Nat.mul_comm]
  set s := l + 2 ^ cm * cz with hs
  have hs_lt : s < M := by
    rcases (by omega : cz = 0 ∨ cz = 1) with h | h <;> rw [hs, h] <;> nlinarith
  have hrM : r ≤ M := by omega
  have u0zp : bitN u0 zP = cz := by
    simp only [u0]; rw [bitN_setRegN_off (Or.inl hzd)]
  have u0b : bitN u0 (acc + cm) = b := by
    simp only [u0]; rw [bitN_setRegN_off (Or.inl (by omega))]
  have e1 : w1 = setRegN (setRegN u0 (acc + cm) 1 cz) zP 1 b := by
    simp only [w1]; rw [swap1_eq (by omega), u0zp, u0b]
  have g1s : getRegN w1 acc (cm + 1) = s := by
    rw [e1, getRegN_setRegN_off (Or.inl (by omega)), getRegN_setRegN_top]
    simp only [u0]
    rw [getRegN_setRegN_off (Or.inl (by omega)), Nat.mod_eq_of_lt hcz2]
  have e2 : w2 = setRegN w1 acc (cm + 1) (M - 1 - s) := by
    simp only [w2]; rw [xorRegN_ones, g1s]
  have g2r : getRegN w2 rB cm = r := by
    rw [e2, getRegN_setRegN_off (Or.inl (by omega)), e1, getRegN_setRegN_off (Or.inl (by omega)),
      getRegN_setRegN_off (Or.inl (by omega))]
    simp only [u0]; rw [getRegN_setRegN_off (Or.inl (by omega))]
  have g2a : getRegN w2 add (cm + 2) = 0 := by
    rw [e2, getRegN_setRegN_off (Or.inr (by omega)), e1, getRegN_setRegN_off (Or.inr (by omega)),
      getRegN_setRegN_off (Or.inr (by omega))]
    simp only [u0]; rw [getRegN_setRegN_same, Nat.zero_mod]
  have g2a' : ∀ m, m ≤ cm + 2 → getRegN w2 add m = 0 := fun m hm ↦ by
    have : getRegN w2 add m = getRegN w2 add (cm + 2) % 2 ^ m := by
      unfold getRegN; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm)]
    rw [this, g2a, Nat.zero_mod]
  have e3 : w3 = setRegN w2 add cm r := by
    simp only [w3]; rw [getRegSN_one, xorRegSN_one, g2r, xorRegN_of_zero (g2a' cm (by omega))]
  have hcarry : setRegN w3 (add + (cm + 1)) 1 0 = w3 := by
    apply setRegN_eq_self
    rw [e3, getRegN_setRegN_off (Or.inr (by omega))]
    have : getRegN w2 (add + (cm + 1)) 1 = 0 := by
      rw [e2, getRegN_setRegN_off (Or.inr (by omega)), e1,
        getRegN_setRegN_off (Or.inr (by omega)), getRegN_setRegN_off (Or.inr (by omega))]
      simp only [u0]; rw [getRegN_setRegN_zero_sub ⟨by omega, by omega⟩]
    rw [this, Nat.zero_mod]
  have g3c : getRegN w3 acc (cm + 1) = M - 1 - s := by
    rw [e3, getRegN_setRegN_off (Or.inl (by omega)), e2, getRegN_setRegN_same,
      Nat.mod_eq_of_lt (by omega)]
  have g3a : getRegN w3 add (cm + 1) = r := by
    rw [e3]; exact getRegN_setRegN_low (by omega) hr_lt (g2a' (cm + 1) (by omega))
  have e4 : w4 = setRegN w3 acc (cm + 1) (M - 1 - s + r) := by
    simp only [w4]; rw [hcarry]; unfold addN; rw [g3c, g3a]
  have g4r : getRegN w4 rB cm = r := by
    rw [e4, getRegN_setRegN_off (Or.inl (by omega)), e3, getRegN_setRegN_off (Or.inl (by omega)),
      g2r]
  have g4a : getRegN w4 add cm = r := by
    rw [e4, getRegN_setRegN_off (Or.inr (by omega)), e3, getRegN_setRegN_same,
      Nat.mod_eq_of_lt hr_lt]
  have e5 : w5 = setRegN w4 add cm 0 := by
    simp only [w5]; rw [getRegSN_one, xorRegSN_one, g4r]; unfold xorRegN
    rw [g4a, show Nat.xor r r = 0 from Nat.xor_self r]
  have g5c : getRegN w5 acc (cm + 1) = (M - 1 - s + r) % M := by
    rw [e5, getRegN_setRegN_off (Or.inl (by omega)), e4, getRegN_setRegN_same]
  set d := (s + M - r) % M with hd
  have hdd : unfoldDN cm rB acc zP z = d := by
    unfold unfoldDN
    rw [← hl, ← hr, ← hcz, show 2 ^ (cm + 1) = M from rfl, modSub_any_eq hrM]
  have e6 : w6 = setRegN w5 acc (cm + 1) d := by
    simp only [w6]; rw [xorRegN_ones, g5c, ones_add_ones hMpos hs_lt hrM]
  have hd_lt : d < M := Nat.mod_lt _ hMpos
  have b6z : bitN w6 zP = b := by
    rw [e6, bitN_setRegN_off (Or.inr (by omega)), e5, bitN_setRegN_off (Or.inl hzd), e4,
      bitN_setRegN_off (Or.inr (by omega)), e3, bitN_setRegN_off (Or.inl hzd), e2,
      bitN_setRegN_off (Or.inr (by omega)), e1, bitN_setRegN_at]
    have : b < 2 := bitN_lt_two _ _
    omega
  have b6c : bitN w6 (acc + cm) = d >>> cm := by
    rw [e6]
    unfold bitN
    rw [testBit_setRegN, ite_eq_left (show acc ≤ acc + cm ∧ acc + cm < acc + (cm + 1) by omega),
      show acc + cm - acc = cm by omega]
    have hlt : d >>> cm < 2 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact hd_lt)
    have hbt : d.testBit cm = decide (d >>> cm % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    have h01 : d >>> cm = 0 ∨ d >>> cm = 1 := by
      generalize d >>> cm = s' at hlt ⊢; omega
    rcases h01 with h | h <;> simp [hbt, h]
  rw [swap1_eq (by omega), b6z, b6c]
  unfold unfoldOutN
  rw [hdd]
  apply Nat.eq_of_testBit_eq; intro q
  rw [e6, e5, e4, e3, e2, e1]
  simp only [testBit_setRegN]
  simp only [u0]
  by_cases hq1 : q = zP
  · subst hq1; simp only [show q ≤ q ∧ q < q + 1 by omega, and_self, ite_true, hr]
  by_cases hq2 : q = acc + cm
  · subst hq2
    simp only [ite_false,
      show acc + cm ≤ acc + cm ∧ acc + cm < acc + cm + 1 by omega, Nat.sub_self,
      show ¬(zP ≤ acc + cm ∧ acc + cm < zP + 1) by omega,
      show ¬(add ≤ acc + cm ∧ acc + cm < add + (cm + 2)) by omega,
      show ¬(add ≤ acc + cm ∧ acc + cm < add + cm) by omega,
      show acc ≤ acc + cm ∧ acc + cm < acc + (cm + 1) by omega]
    rw [hb]
    cases h : z.testBit (acc + cm) <;> simp [h, bitN]
  by_cases hq3 : acc ≤ q ∧ q < acc + cm
  · simp only [show ¬(zP ≤ q ∧ q < zP + 1) by omega, ite_false, hq3, ite_true,
      show ¬(acc + cm ≤ q ∧ q < acc + cm + 1) by omega,
      show ¬(add ≤ q ∧ q < add + cm) by omega,
      show acc ≤ q ∧ q < acc + (cm + 1) by omega, Nat.testBit_mod_two_pow,
      decide_eq_true (show q - acc < cm by omega), Bool.true_and, and_self, hr]
  by_cases hq4 : add ≤ q ∧ q < add + (cm + 2)
  · have hu0 : (setRegN z add (cm + 2) 0).testBit q = false := by
      rw [testBit_setRegN, ite_eq_left hq4, Nat.zero_testBit]
    simp only [show ¬(zP ≤ q ∧ q < zP + 1) by omega, ite_false,
      show ¬(acc + cm ≤ q ∧ q < acc + cm + 1) by omega, hq4, hq3,
      show ¬(acc ≤ q ∧ q < acc + (cm + 1)) by omega, Nat.zero_testBit, hu0]
    by_cases hq5 : add ≤ q ∧ q < add + cm
    · simp [hq5]
    · simp
      intro h1 h2
      omega
  · simp only [show ¬(zP ≤ q ∧ q < zP + 1) by omega, ite_false,
      show ¬(acc + cm ≤ q ∧ q < acc + cm + 1) by omega, hq4, hq3,
      show ¬(acc ≤ q ∧ q < acc + (cm + 1)) by omega,
      show ¬(add ≤ q ∧ q < add + cm) by omega]
    rw [testBit_setRegN, ite_eq_right hq4]

def uP : SExpr := .app "setReg" [.var "z", .var "addBase", (SExpr.var "cm").add (.lit 2), .lit 0]

def uMod : SExpr :=
  SExpr.mod (SExpr.sub ((SExpr.app "getReg" [.var "z", .var "accBase", .var "cm"]).add
      (((SExpr.lit 2).pow (.var "cm")).mul (.app "bit" [.var "z", .var "zPos"])))
    (.app "getReg" [.var "z", .var "rBase", .var "cm"]))
    ((SExpr.lit 2).pow ((SExpr.var "cm").add (.lit 1)))

def uQ : SExpr :=
  .app "setReg" [.app "setReg" [uP, .var "accBase", .var "cm",
    SExpr.mod uMod ((SExpr.lit 2).pow (.var "cm"))], .var "zPos", .lit 1,
    SExpr.shr uMod (.var "cm")]

theorem u_binders : rwUnfold1.binders = [("α", none)] := rfl
theorem u_assumes : rwUnfold1.assumes = some { ket := fullKet uP } := rfl
theorem u_ensures : rwUnfold1.ensures = some { ket := fullKet uQ } := rfl

theorem uP_value (F : Nat) (cc : Ctx) {z cm rB acc zP add : Nat} (h : FoldLk cc cm rB acc zP add)
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc uP = (setRegN z add (cm + 2) 0 : ℂ) :=
  setReg_value newDefs new_setReg_lookup F cc _ _ _ _ z add (cm + 2) 0 (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ h.add) (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.cm)
      (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _)

theorem uMod_value (F : Nat) (cc : Ctx) {z cm rB acc zP add : Nat}
    (h : FoldLk cc cm rB acc zP add) (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 1) cc uMod = (unfoldDN cm rB acc zP z : ℂ) := by
  have vz := valN_var newDefs F cc _ _ hz
  exact valN_modSubAny _ _ _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _
      (getReg_value newDefs new_getReg_lookup F cc _ _ _ z acc cm vz (valN_var _ _ _ _ _ h.acc)
        (valN_var _ _ _ _ _ h.cm))
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 cm (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ h.cm))
        (bit_value_gen newDefs new_bit_lookup F cc _ _ z zP vz (valN_var _ _ _ _ _ h.zP))))
    (getReg_value newDefs new_getReg_lookup F cc _ _ _ z rB cm vz (valN_var _ _ _ _ _ h.rB)
      (valN_var _ _ _ _ _ h.cm))
    (valN_pow _ _ _ _ _ 2 (cm + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.cm) (evalF_lit_any _ _ _ _)))
    (Nat.two_pow_pos _)

theorem uQ_value (F : Nat) (cc : Ctx) {z cm rB acc zP add : Nat}
    (h : FoldLk cc cm rB acc zP add) (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3) cc uQ = (unfoldOutN cm rB acc zP add z : ℂ) := by
  have e := setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ _ zP 1 _
    (setReg_value newDefs new_setReg_lookup (F + 1) cc _ _ _ _ _ acc cm _
      (uP_value F cc h hz) (valN_var _ _ _ _ _ h.acc) (valN_var _ _ _ _ _ h.cm)
      (valN_mod _ _ _ _ _ _ _ (uMod_value F cc h hz)
        (valN_pow _ _ _ _ _ 2 cm (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.cm))
        (Nat.two_pow_pos cm)))
    (valN_var _ _ _ _ _ h.zP) (evalF_lit_any _ _ _ _)
    (valN_shr _ _ _ _ _ _ cm (uMod_value (F + 1) cc h hz) (valN_var _ _ _ _ _ h.cm))
  unfold uQ unfoldOutN
  rw [Nat.shiftRight_eq_div_pow]
  exact e

theorem unfold_geom (F : Nat) (c : Ctx) {dim cm rB acc zP add : Nat}
    (hc : Binds c (foldBinds dim cm rB acc zP add))
    (hr : SProp'.holds newDefs F c rwUnfold1.requires) : FoldGeom dim cm rB acc zP add :=
  fold_geom F c hc hr

theorem unfold_req (F : Nat) (c : Ctx) {dim cm rB acc zP add : Nat}
    (hc : Binds c (foldBinds dim cm rB acc zP add)) (G : FoldGeom dim cm rB acc zP add) :
    SProp'.holds newDefs F c rwUnfold1.requires := fold_req F c hc G

/-- the unfold's seven callees compose to its output -/
theorem unfold_action {dim cm rB acc zP add : Nat} (G : FoldGeom dim cm rB acc zP add)
    {C₁ C₂ C₃ C₄ C₅ C₆ C₇ : BaseCom dim}
    (p1 : PairAction C₁ id (fun z ↦ word dim (swapRegSN z (acc + cm) 1 zP 1 1)))
    (p2 : PairAction C₂ id (fun z ↦ word dim (xorRegN z acc (cm + 1) (2 ^ (cm + 1) - 1))))
    (p3 : PairAction C₃ id (fun z ↦ word dim (xorRegSN z add 1 cm (getRegSN z rB 1 cm))))
    (p4 : PairAction C₄ (fun z ↦ setRegN z (add + (cm + 1)) 1 0)
      (fun z ↦ word dim (addN (cm + 1) acc add (setRegN z (add + (cm + 1)) 1 0))))
    (p5 : PairAction C₅ id (fun z ↦ word dim (xorRegSN z add 1 cm (getRegSN z rB 1 cm))))
    (p6 : PairAction C₆ id (fun z ↦ word dim (xorRegN z acc (cm + 1) (2 ^ (cm + 1) - 1))))
    (p7 : PairAction C₇ id (fun z ↦ word dim (swapRegSN z (acc + cm) 1 zP 1 1))) :
    PairAction (Com.useq C₁ (Com.useq C₂ (Com.useq C₃ (Com.useq C₄ (Com.useq C₅
      (Com.useq C₆ C₇)))))) (fun z ↦ setRegN z add (cm + 2) 0)
      (fun z ↦ word dim (unfoldOutN cm rB acc zP add z)) := by
  have hcm := G.hcm; have hra := G.hra; have haz := G.haz; have hzd := G.hzd
  have hfit := G.hfit
  let U0 := fun z ↦ setRegN z add (cm + 2) 0
  let W1 := fun z ↦ swapRegSN (U0 z) (acc + cm) 1 zP 1 1
  let W2 := fun z ↦ xorRegN (W1 z) acc (cm + 1) (2 ^ (cm + 1) - 1)
  let W3 := fun z ↦ xorRegSN (W2 z) add 1 cm (getRegSN (W2 z) rB 1 cm)
  let W4 := fun z ↦ addN (cm + 1) acc add (setRegN (W3 z) (add + (cm + 1)) 1 0)
  let W5 := fun z ↦ xorRegSN (W4 z) add 1 cm (getRegSN (W4 z) rB 1 cm)
  let W6 := fun z ↦ xorRegN (W5 z) acc (cm + 1) (2 ^ (cm + 1) - 1)
  have hsw : ∀ w, w < 2 ^ dim → swapRegSN w (acc + cm) 1 zP 1 1 < 2 ^ dim := fun w hw ↦
    swapRegSN_lt_one (by omega) (by omega) hw
  have hx : ∀ w, w < 2 ^ dim → xorRegN w acc (cm + 1) (2 ^ (cm + 1) - 1) < 2 ^ dim :=
    fun w hw ↦ by unfold xorRegN; exact setRegN_lt hw (by omega)
  have hs : ∀ w, w < 2 ^ dim → xorRegSN w add 1 cm (getRegSN w rB 1 cm) < 2 ^ dim :=
    fun w hw ↦ xorRegSN_lt (by omega) hw (fun i hi ↦ by omega)
  have ha : ∀ w, w < 2 ^ dim →
      addN (cm + 1) acc add (setRegN w (add + (cm + 1)) 1 0) < 2 ^ dim :=
    fun w hw ↦ by unfold addN; exact setRegN_lt (setRegN_lt hw (by omega)) (by omega)
  have b0 : ∀ z, z < 2 ^ dim → U0 z < 2 ^ dim := fun z hz ↦ setRegN_lt hz (by omega)
  have b1 : ∀ z, z < 2 ^ dim → W1 z < 2 ^ dim := fun z hz ↦ hsw _ (b0 z hz)
  have b2 : ∀ z, z < 2 ^ dim → W2 z < 2 ^ dim := fun z hz ↦ hx _ (b1 z hz)
  have b3 : ∀ z, z < 2 ^ dim → W3 z < 2 ^ dim := fun z hz ↦ hs _ (b2 z hz)
  have b4 : ∀ z, z < 2 ^ dim → W4 z < 2 ^ dim := fun z hz ↦ ha _ (b3 z hz)
  have b5 : ∀ z, z < 2 ^ dim → W5 z < 2 ^ dim := fun z hz ↦ hs _ (b4 z hz)
  have b6 : ∀ z, z < 2 ^ dim → W6 z < 2 ^ dim := fun z hz ↦ hx _ (b5 z hz)
  have hc3 : ∀ z, setRegN (W3 z) (add + (cm + 1)) 1 0 = W3 z := fun z ↦ by
    apply setRegN_eq_self
    show getRegN (xorRegSN (W2 z) add 1 cm (getRegSN (W2 z) rB 1 cm)) (add + (cm + 1)) 1 = _
    rw [xorRegSN_one]; unfold xorRegN
    rw [getRegN_setRegN_off (Or.inr (by omega))]
    show getRegN (setRegN (W1 z) acc (cm + 1) _) (add + (cm + 1)) 1 = _
    rw [getRegN_setRegN_off (Or.inr (by omega))]
    show getRegN (swapRegSN (setRegN z add (cm + 2) 0) (acc + cm) 1 zP 1 1) (add + (cm + 1)) 1 = _
    rw [swap1_eq (by omega), getRegN_setRegN_off (Or.inr (by omega)),
      getRegN_setRegN_off (Or.inr (by omega)),
      getRegN_setRegN_zero_sub ⟨by omega, by omega⟩, Nat.zero_mod]
  have q1 : PairAction C₁ U0 (fun z ↦ word dim (W1 z)) := p1.pre U0 b0
  have q2 : PairAction C₂ W1 (fun z ↦ word dim (W2 z)) := p2.precomp W1 b1
  have q3 : PairAction C₃ W2 (fun z ↦ word dim (setRegN (W3 z) (add + (cm + 1)) 1 0)) :=
    (p3.precomp W2 b2).congr (fun z _ ↦ by rw [hc3])
  have q4 : PairAction C₄ (fun z ↦ setRegN (W3 z) (add + (cm + 1)) 1 0)
      (fun z ↦ word dim (W4 z)) := p4.precomp W3 b3
  have q5 : PairAction C₅ W4 (fun z ↦ word dim (W5 z)) := p5.precomp W4 b4
  have q6 : PairAction C₆ W5 (fun z ↦ word dim (W6 z)) := p6.precomp W5 b5
  have q7 : PairAction C₇ W6 (fun z ↦ word dim (swapRegSN (W6 z) (acc + cm) 1 zP 1 1)) :=
    p7.precomp W6 b6
  refine (q1.then (q2.then (q3.then (q4.then (q5.then (q6.then q7)))))).congr
    (fun z _ ↦ ?_)
  show word dim (swapRegSN (W6 z) (acc + cm) 1 zP 1 1) = _
  rw [unfold_word G z]

/-- **`geUnfoldOne` from its seven calls' rows.** -/
theorem unfold_parsedCall (F dim cm rB acc zP add : Nat) (c : Ctx)
    (hc : Binds c (foldBinds dim cm rB acc zP add)) (aenv : ArrEnv)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 15) env
        (Circ.call "geUnfoldOne" [GExpr.lit cm, GExpr.lit rB, GExpr.lit acc, GExpr.lit zP,
          GExpr.lit add] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwUnfold1 newDefs (F + 3) c dim C := by
  have hs : Binds (bindCtx c (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase" dim 1 1
      (acc + cm) 1 zP)) (stridedBinds "bits" "aStride" "aBase" "yStride" "yBase" dim 1 1
      (acc + cm) 1 zP) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have hp : Binds (bindCtx c (cpcBinds dim acc (2 ^ (cm + 1) - 1) (cm + 1)))
      (cpcBinds dim acc (2 ^ (cm + 1) - 1) (cm + 1)) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have h2 : Binds (bindCtx c (ccBinds dim cm 1 rB 1 add)) (ccBinds dim cm 1 rB 1 add) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C₁, hl₁, hr₁⟩ := (sw_parsedCall (F + 7) dim 1 (acc + cm) 1 zP 1 _ hs aenv env venv)
  obtain ⟨C₂, hl₂, hr₂⟩ := (cpc_parsedCall F (F + 8) dim acc (2 ^ (cm + 1) - 1) (cm + 1) _ hp aenv
      env venv)
  obtain ⟨C₃, hl₃, hr₃⟩ := (cc_parsedCall F (F + 8) dim cm 1 rB 1 add _ h2 aenv env venv)
  obtain ⟨C₄, hl₄, hr₄⟩ := (adder_parsedCall (F + 1) dim (cm + 1) acc add _ (chainCtx_bind c dim
      (cm + 1) acc add) aenv
      env venv)
  obtain ⟨C₅, hl₅, hr₅⟩ := (cc_parsedCall F (F + 6) dim cm 1 rB 1 add _ h2 aenv env venv)
  obtain ⟨C₆, hl₆, hr₆⟩ := (cpc_parsedCall F (F + 4) dim acc (2 ^ (cm + 1) - 1) (cm + 1) _ hp aenv
      env venv)
  obtain ⟨C₇, hl₇, hr₇⟩ := (sw_parsedCall (F + 2) dim 1 (acc + cm) 1 zP 1 _ hs aenv env venv)
  refine ⟨Com.useq C₁ (Com.useq C₂ (Com.useq C₃ (Com.useq C₄ (Com.useq C₅
    (Com.useq C₆ C₇))))), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (F + 15) env
        (Circ.call "geUnfoldOne" [GExpr.lit cm, GExpr.lit rB, GExpr.lit acc, GExpr.lit zP,
          GExpr.lit add] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (F + 7 + 6) env
            (Circ.call "accYSwapG" [GExpr.lit 1, GExpr.lit (acc + cm), GExpr.lit 1, GExpr.lit zP,
              GExpr.lit 1] MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (F + 8 + 4) env
              (Circ.call "cPrepConst" [GExpr.lit acc, GExpr.lit (2 ^ (cm + 1) - 1),
                GExpr.lit (cm + 1)] MapExpr.idM))
            (Circ.seq
              (elabAt geGadgets aenv (F + 8 + 3) env
                (Circ.call "cxCascade" [GExpr.lit cm, GExpr.lit 1, GExpr.lit rB, GExpr.lit 1,
                  GExpr.lit add] MapExpr.idM))
              (Circ.seq
                (elabAt geGadgets aenv (F + 1 + 9) env
                  (Circ.call "relocAdder" [GExpr.lit (cm + 1), GExpr.lit acc, GExpr.lit add]
                    MapExpr.idM))
                (Circ.seq
                  (elabAt geGadgets aenv (F + 6 + 3) env
                    (Circ.call "cxCascade" [GExpr.lit cm, GExpr.lit 1, GExpr.lit rB,
                      GExpr.lit 1, GExpr.lit add] MapExpr.idM))
                  (Circ.seq
                    (elabAt geGadgets aenv (F + 4 + 4) env
                      (Circ.call "cPrepConst" [GExpr.lit acc, GExpr.lit (2 ^ (cm + 1) - 1),
                        GExpr.lit (cm + 1)] MapExpr.idM))
                    (elabAt geGadgets aenv (F + 2 + 6) env
                      (Circ.call "accYSwapG" [GExpr.lit 1, GExpr.lit (acc + cm), GExpr.lit 1,
                        GExpr.lit zP, GExpr.lit 1] MapExpr.idM))))))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ hl₁ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₂
      (toBaseCom_seq aenv venv 0 _ _ _ _ hl₃ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₄
        (toBaseCom_seq aenv venv 0 _ _ _ _ hl₅ (toBaseCom_seq aenv venv 0 _ _ _ _ hl₆ hl₇)))))
  · apply block_of_pairActionR rwUnfold1 newDefs (F + 3) dim c _ uP _
      (fun z ↦ setRegN z add (cm + 2) 0) (fun z ↦ word dim (unfoldOutN cm rB acc zP add z))
      u_binders u_assumes u_ensures (hc.get "dim" dim)
      (fun g _ z ↦ uP_value (F + 2) _ (foldLk_w hc g z) (wordVar c g z))
      (fun g _ ↦ fullKet_out1 newDefs (F + 3) dim c uQ _ (hc.get "dim" dim) g (fun z ↦
        uQ_value F _ (foldLk_w hc g z) (wordVar c g z)))
      (fun g _ ↦ fullKet_wires newDefs (F + 3) dim _ uQ (hc.get "dim" dim))
    intro g hreq
    have G := unfold_geom _ _ (hc.amp g) hreq
    have hcm := G.hcm; have hra := G.hra; have haz := G.haz; have hzd := G.hzd
    have hfit := G.hfit
    have SG : StridedGeom dim cm rB 1 add 1 :=
      ⟨by omega, by omega, fun i hi ↦ ⟨by omega, by omega⟩, fun i j hi hj ↦ by omega⟩
    have WG : StridedGeom dim 1 (acc + cm) 1 zP 1 :=
      ⟨one_pos, one_pos, fun i hi ↦ ⟨by omega, by omega⟩, fun i j hi hj ↦ by omega⟩
    exact unfold_action G
      (sw_rowAction (F + 7) dim 1 (acc + cm) 1 zP 1 _ hs WG C₁ hr₁)
      (cpc_rowAction F dim acc (2 ^ (cm + 1) - 1) (cm + 1) _ hp (by omega) C₂
        hr₂)
      (cc_rowAction F dim cm 1 rB 1 add _ h2 SG C₃ hr₃)
      (adder_rowAction (F + 1) dim (cm + 1) acc add _ (chainCtx_bind c dim (cm + 1) acc add)
        ⟨by omega, by omega, by omega⟩ C₄ hr₄)
      (cc_rowAction F dim cm 1 rB 1 add _ h2 SG C₅ hr₅)
      (cpc_rowAction F dim acc (2 ^ (cm + 1) - 1) (cm + 1) _ hp (by omega) C₆
        hr₆)
      (sw_rowAction (F + 2) dim 1 (acc + cm) 1 zP 1 _ hs WG C₇ hr₇)

theorem unfold_rowAction (F dim cm rB acc zP add : Nat) (c : Ctx)
    (hc : Binds c (foldBinds dim cm rB acc zP add)) (G : FoldGeom dim cm rB acc zP add)
    (C : BaseCom dim) (hrow : Block rwUnfold1 newDefs (F + 3) c dim C) :
    PairAction C (fun z ↦ setRegN z add (cm + 2) 0)
      (fun z ↦ word dim (unfoldOutN cm rB acc zP add z)) :=
  pairAction_of_blockR rwUnfold1 newDefs (F + 3) dim c C uP _ _ _ u_binders u_assumes u_ensures
    (hc.get "dim" dim)
    (fun g _ z ↦ uP_value (F + 2) _ (foldLk_w hc g z) (wordVar c g z))
    (fun g _ ↦ fullKet_out1 newDefs (F + 3) dim c uQ _ (hc.get "dim" dim) g (fun z ↦
      uQ_value F _ (foldLk_w hc g z) (wordVar c g z)))
    (fun g _ ↦ fullKet_wires newDefs (F + 3) dim _ uQ (hc.get "dim" dim))
    (fun g ↦ unfold_req _ _ (hc.amp g) G) hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.fold_parsedCall
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.unfold_parsedCall
