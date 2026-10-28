import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutRecordFrame
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.SuccessEventBindings
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain

/-!
# GE2021 top readout event: the parsed good-pair outcome and its probability

This module interprets the actual parsed GE2021 top `outcomes`. It defines the record-band start
`readStart`, the two exponent words `firstWord` and `secondWord`/`secondWordNE`, and the good-pair events
`event` and `eventNE` (the second word ending at `nA + ehL`, the event GE2021 reads), with `rfl` shape pins
against the parsed row. `event_holds_iff` and `event_holds_iffNE` show that the parsed event is the analytic
nonzero good-pair predicate on the two decoded readout words, and `eventProb_eq_diagonal_of_geometry`,
`eventProb_eq_exponent_band_of_geometry` and their `NE` forms express its probability as a diagonal sum
and as the exponent band's reading probability. The source expressions are projections of the parsed row,
not a replacement event or probability model.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Audit.SuccessEventBindings (ge_bmodAbs_definition)
open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (geDefs geTopReq measLaChainN measLaChain_value)

/-- the record band start: the lookup-release records come first -/
def readStart : SExpr :=
  .app "measLaChain" [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]

/-- the first exponent register's records -/
def firstWord : SExpr := .bandRead .c readStart (.add readStart (.var "nA")) (.lit 1)

/-- the second register's records, read up to `numMults·wExp` (every exponent wire a record) -/
def secondWord : SExpr :=
  .bandRead .c (.add readStart (.var "nA")) (.add readStart (.mul (.var "numMults") (.var "wExp")))
    (.lit 1)

/-- the good-pair event on those two words: CainXu2026's top `outcomes` -/
def event : SProp' :=
  nonzeroGoodPairTest (.var "ehM") (.var "ehL") (.var "ehD") firstWord secondWord

/-- the second register's records, read up to `nA + ehL`: the last window may be partial -/
def secondWordNE : SExpr :=
  .bandRead .c (.add readStart (.var "nA")) (.add (.add readStart (.var "nA")) (.var "ehL"))
    (.lit 1)

/-- the good-pair event GE2021's top `outcomes` reads -/
def eventNE : SProp' :=
  nonzeroGoodPairTest (.var "ehM") (.var "ehL") (.var "ehD") firstWord secondWordNE

theorem event_shape :
    event = nonzeroGoodPairTest (.var "ehM") (.var "ehL") (.var "ehD")
      firstWord secondWord := rfl

theorem firstWord_shape :
    firstWord = .bandRead .c readStart (.add readStart (.var "nA")) (.lit 1) := rfl

theorem secondWord_shape :
    secondWord = .bandRead .c (.add readStart (.var "nA"))
      (.add readStart (.mul (.var "numMults") (.var "wExp"))) (.lit 1) := rfl

theorem readStart_shape :
    readStart = .app "measLaChain"
      [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"] := rfl

/-- The source's record-prefix expression is evaluated by its maintained resource lemma. -/
theorem readStart_value (F : Nat) (c : Ctx) (we wm W nm nw : Nat)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ)) :
    SExpr.evalF geDefs (F + 5) c readStart = (measLaChainN we wm W nm nw : ℂ) := by
  rw [readStart_shape]
  apply measLaChain_value F c _ _ _ _ _ we wm W nm nw <;>
    intro f <;> simp only [evalF_var_any, hwe, hwm, hW, hnm, hnw]

/-- The two source band expressions decode exactly their own contiguous record slots. -/
theorem word_values (F : Nat) (c : Ctx) (we wm W nm nw na nb : Nat)
    (hnt : nm * we = na + nb)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ)) :
    SExpr.evalF geDefs (F + 5) c firstWord =
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + j)) na : ℂ) ∧
      SExpr.evalF geDefs (F + 5) c secondWord =
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + na + j)) nb : ℂ) := by
  have hs := readStart_value F c we wm W nm nw hwe hwm hW hnm hnw
  have ha : SExpr.evalF geDefs (F + 5) c (.add readStart (.var "nA")) =
      ((measLaChainN we wm W nm nw + na : Nat) : ℂ) := by
    rw [evalF_add_any, hs, evalF_var_any, hna, Nat.cast_add]
  have hb : SExpr.evalF geDefs (F + 5) c
      (.add readStart (.mul (.var "numMults") (.var "wExp"))) =
      (((measLaChainN we wm W nm nw + na) + nb : Nat) : ℂ) := by
    rw [evalF_add_any, hs, evalF_mul_any, evalF_var_any, evalF_var_any, hnm, hwe]
    rw [← Nat.cast_mul, hnt]
    push_cast
    ring
  constructor
  · rw [firstWord_shape]
    exact evalF_bandRead_eq_bitWord geDefs (F + 5) c .c _ _ _ na hs ha
  · rw [secondWord_shape]
    exact evalF_bandRead_eq_bitWord geDefs (F + 5) c .c _ _ _ nb ha hb

/-- The actual parsed event is the analytic nonzero good-pair predicate on the two decoded
source readout words, for every record assignment and all other context components. -/
theorem event_holds_iff (F : Nat) (c : Ctx) (we wm W nm nw na m ℓ d : Nat)
    (hm : 2 ≤ m) (hnt : nm * we = na + ℓ)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hM : c.lookupVar "ehM" = (m : ℂ))
    (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hD : c.lookupVar "ehD" = (d : ℂ)) :
    SProp'.holds geDefs (F + 6) c event ↔
      EHGoodPair m ℓ d
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + j)) na)
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + na + j)) ℓ) ∧
      bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + j)) na ≠ 0 := by
  rw [event_shape]
  have hwords := word_values F c we wm W nm nw na ℓ hnt hwe hwm hW hnm hnw hna
  have hwords' := word_values (F + 1) c we wm W nm nw na ℓ hnt hwe hwm hW hnm hnw hna
  apply holds_nonzeroGoodPairTest_iff geDefs (F + 5) c "u" "n" (by decide)
    _ _ _ _ _ m ℓ d _ _ hm ge_bmodAbs_definition
  · simp only [evalF_var_any, hM]
  · simp only [evalF_var_any, hL]
  · simp only [evalF_var_any, hD]
  · exact hwords.1
  · exact hwords.2
  · simp only [evalF_var_any, hM]
  · exact hwords'.1

/-- The actual event's full observation window includes the ignored release prefix and
ends exactly after the two adjacent exponent-readout bands. -/
theorem eventWidth_value (F : Nat) (c : Ctx) (we wm W nm nw na nb : Nat)
    (hnt : nm * we = na + nb)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ)) :
    eventWidth geDefs (F + 5) c event = measLaChainN we wm W nm nw + na + nb := by
  have hs := readStart_value F c we wm W nm nw hwe hwm hW hnm hnw
  rw [readStart_shape] at hs
  simp [eventWidth, event_shape, nonzeroGoodPairTest, firstWord_shape,
    secondWord_shape, readStart_shape, SProp'.cBands, SExpr.cBands,
    evalF_add_any, evalF_mul_any, evalF_var_any, hs, hna, hnm, hwe,
    ← Nat.cast_mul, ← Nat.cast_add, FormalRV.QParamSpec.BasisRail.toN_cast, hnt]
  omega

/-! ### GE2021's event: the second word ends at `nA + ehL` -/

/-- The two source band expressions decode exactly their own contiguous record slots. -/
theorem word_valuesNE (F : Nat) (c : Ctx) (we wm W nm nw na nb : Nat)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hL : c.lookupVar "ehL" = (nb : ℂ)) :
    SExpr.evalF geDefs (F + 5) c firstWord =
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + j)) na : ℂ) ∧
      SExpr.evalF geDefs (F + 5) c secondWordNE =
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + na + j)) nb : ℂ) := by
  have hs := readStart_value F c we wm W nm nw hwe hwm hW hnm hnw
  have ha : SExpr.evalF geDefs (F + 5) c (.add readStart (.var "nA")) =
      ((measLaChainN we wm W nm nw + na : Nat) : ℂ) := by
    rw [evalF_add_any, hs, evalF_var_any, hna, Nat.cast_add]
  have hb : SExpr.evalF geDefs (F + 5) c (.add (.add readStart (.var "nA")) (.var "ehL")) =
      (((measLaChainN we wm W nm nw + na) + nb : Nat) : ℂ) := by
    simp only [evalF_add_any, evalF_var_any, hs, hna, hL]
    push_cast
    ring
  constructor
  · rw [firstWord_shape]
    exact evalF_bandRead_eq_bitWord geDefs (F + 5) c .c _ _ _ na hs ha
  · exact evalF_bandRead_eq_bitWord geDefs (F + 5) c .c _ _ _ nb ha hb

/-- GE2021's parsed event is the analytic nonzero good-pair predicate on its two words. -/
theorem event_holds_iffNE (F : Nat) (c : Ctx) (we wm W nm nw na m ℓ d : Nat)
    (hm : 2 ≤ m)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hM : c.lookupVar "ehM" = (m : ℂ))
    (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hD : c.lookupVar "ehD" = (d : ℂ)) :
    SProp'.holds geDefs (F + 6) c eventNE ↔
      EHGoodPair m ℓ d
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + j)) na)
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + na + j)) ℓ) ∧
      bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + j)) na ≠ 0 := by
  have hwords := word_valuesNE F c we wm W nm nw na ℓ hwe hwm hW hnm hnw hna hL
  have hwords' := word_valuesNE (F + 1) c we wm W nm nw na ℓ hwe hwm hW hnm hnw hna hL
  apply holds_nonzeroGoodPairTest_iff geDefs (F + 5) c "u" "n" (by decide)
    _ _ _ _ _ m ℓ d _ _ hm ge_bmodAbs_definition
  · simp only [evalF_var_any, hM]
  · simp only [evalF_var_any, hL]
  · simp only [evalF_var_any, hD]
  · exact hwords.1
  · exact hwords.2
  · simp only [evalF_var_any, hM]
  · exact hwords'.1

/-- GE2021's event's observation window ends after the two exponent-record bands. -/
theorem eventWidth_valueNE (F : Nat) (c : Ctx) (we wm W nm nw na nb : Nat)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hL : c.lookupVar "ehL" = (nb : ℂ)) :
    eventWidth geDefs (F + 5) c eventNE = measLaChainN we wm W nm nw + na + nb := by
  have hs := readStart_value F c we wm W nm nw hwe hwm hW hnm hnw
  rw [readStart_shape] at hs
  simp [eventWidth, eventNE, nonzeroGoodPairTest, firstWord_shape, secondWordNE,
    readStart_shape, SProp'.cBands, SExpr.cBands, evalF_add_any, evalF_var_any, hs, hna, hL,
    ← Nat.cast_add, FormalRV.QParamSpec.BasisRail.toN_cast]

section SelectedEvent

variable (F : Nat) (c : Ctx) (dim we wm W nm nw na m ℓ d : Nat)
variable (hwe : c.lookupVar "wExp" = (we : ℂ))
variable (hwm : c.lookupVar "wMul" = (wm : ℂ))
variable (hW : c.lookupVar "W" = (W : ℂ))
variable (hnm : c.lookupVar "numMults" = (nm : ℂ))
variable (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
variable (hna : c.lookupVar "nA" = (na : ℂ))
variable (hM : c.lookupVar "ehM" = (m : ℂ))
variable (hL : c.lookupVar "ehL" = (ℓ : ℂ))
variable (hD : c.lookupVar "ehD" = (d : ℂ))
variable (hreq : SProp'.holds geDefs (F + 6) c geTopReq.requires)
variable (hfit : c.recBase + measLaChainN we wm W nm nw + na + ℓ ≤ dim)

include hwe hwm hW hnm hnw hna hM hL hD hreq hfit

omit hreq in
/-- Interpret the common readout event using only its numeric word geometry. -/
theorem eventProb_eq_diagonal_of_geometry
    (hg : 2 ≤ m ∧ na = ℓ + m ∧ nm * we = na + ℓ) (ρ : DensityMat dim) :
    eventProb geDefs (F + 6) c dim ρ event = ∑ i : Fin (2 ^ dim),
      if EHGoodPair m ℓ d
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + measLaChainN we wm W nm nw + j)) na)
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + measLaChainN we wm W nm nw + na + j)) ℓ) ∧
          bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + measLaChainN we wm W nm nw + j)) na ≠ 0
      then ρ i i else 0 := by
  have hwidth := eventWidth_value (F + 1) c we wm W nm nw na ℓ
    hg.2.2 hwe hwm hW hnm hnw hna
  rw [eventProb, hwidth, eventProbAtWidth_eq_diagonal_reading
    geDefs (F + 6) c dim _ ρ event (by omega)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  rw [event_holds_iff F { c with
      regs := Nat.testBit (bitWord (fun j ↦ nat_to_funbool dim i.val (c.recBase + j))
        (measLaChainN we wm W nm nw + na + ℓ)) } we wm W nm nw na m ℓ d hg.1 hg.2.2
    hwe hwm hW hnm hnw hna hM hL hD]
  rw [bitWord_subwindow _ _ (measLaChainN we wm W nm nw) na (by omega),
    bitWord_subwindow _ _ (measLaChainN we wm W nm nw + na) ℓ (by omega)]
  simp only [Nat.add_assoc]

omit hreq in
/-- Interpret the common readout event using only its numeric word geometry. -/
theorem eventProb_eq_exponent_band_of_geometry
    (hg : 2 ≤ m ∧ na = ℓ + m ∧ nm * we = na + ℓ) (ρ : DensityMat dim) :
    eventProb geDefs (F + 6) c dim ρ event =
      ∑ v ∈ Finset.range (2 ^ (na + ℓ)),
        if EHGoodPair m ℓ d (bitWord (Nat.testBit v) na)
            (bitWord (fun j ↦ Nat.testBit v (na + j)) ℓ) ∧
            bitWord (Nat.testBit v) na ≠ 0
        then bandReadsProb dim ((List.range (na + ℓ)).map
          (fun j ↦ c.recBase + measLaChainN we wm W nm nw + j)) v ρ else 0 := by
  rw [eventProb_eq_diagonal_of_geometry F c dim we wm W nm nw na m ℓ d
    hwe hwm hW hnm hnw hna hM hL hD hfit hg]
  have hb := selected_band_eq_diagonal_reading dim (c.recBase + measLaChainN we wm W nm nw)
      (na + ℓ) ρ (fun v ↦
        EHGoodPair m ℓ d (bitWord (Nat.testBit v) na)
          (bitWord (fun j ↦ Nat.testBit v (na + j)) ℓ) ∧
        bitWord (Nat.testBit v) na ≠ 0) (by omega)
  convert hb.symm using 1
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only
    congr 1
    apply propext
    have hl := bitWord_subwindow
      (fun j ↦ nat_to_funbool dim i.val (c.recBase + measLaChainN we wm W nm nw + j))
      (na + ℓ) 0 na (by omega)
    simp only [Nat.zero_add] at hl
    rw [hl, bitWord_subwindow _ (na + ℓ) na ℓ (by omega)]
    simp only [Nat.add_assoc]
  · apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> rfl

omit hreq in
/-- Interpret the common readout event using only its numeric word geometry. -/
theorem eventProb_eq_diagonal_of_geometryNE
    (hg : 2 ≤ m ∧ na = ℓ + m) (ρ : DensityMat dim) :
    eventProb geDefs (F + 6) c dim ρ eventNE = ∑ i : Fin (2 ^ dim),
      if EHGoodPair m ℓ d
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + measLaChainN we wm W nm nw + j)) na)
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + measLaChainN we wm W nm nw + na + j)) ℓ) ∧
          bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + measLaChainN we wm W nm nw + j)) na ≠ 0
      then ρ i i else 0 := by
  have hwidth := eventWidth_valueNE (F + 1) c we wm W nm nw na ℓ
    hwe hwm hW hnm hnw hna hL
  rw [eventProb, hwidth, eventProbAtWidth_eq_diagonal_reading
    geDefs (F + 6) c dim _ ρ eventNE (by omega)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  rw [event_holds_iffNE F { c with
      regs := Nat.testBit (bitWord (fun j ↦ nat_to_funbool dim i.val (c.recBase + j))
        (measLaChainN we wm W nm nw + na + ℓ)) } we wm W nm nw na m ℓ d hg.1
    hwe hwm hW hnm hnw hna hM hL hD]
  rw [bitWord_subwindow _ _ (measLaChainN we wm W nm nw) na (by omega),
    bitWord_subwindow _ _ (measLaChainN we wm W nm nw + na) ℓ (by omega)]
  simp only [Nat.add_assoc]

omit hreq in
/-- Interpret the common readout event using only its numeric word geometry. -/
theorem eventProb_eq_exponent_band_of_geometryNE
    (hg : 2 ≤ m ∧ na = ℓ + m) (ρ : DensityMat dim) :
    eventProb geDefs (F + 6) c dim ρ eventNE =
      ∑ v ∈ Finset.range (2 ^ (na + ℓ)),
        if EHGoodPair m ℓ d (bitWord (Nat.testBit v) na)
            (bitWord (fun j ↦ Nat.testBit v (na + j)) ℓ) ∧
            bitWord (Nat.testBit v) na ≠ 0
        then bandReadsProb dim ((List.range (na + ℓ)).map
          (fun j ↦ c.recBase + measLaChainN we wm W nm nw + j)) v ρ else 0 := by
  rw [eventProb_eq_diagonal_of_geometryNE F c dim we wm W nm nw na m ℓ d
    hwe hwm hW hnm hnw hna hM hL hD hfit hg]
  have hb := selected_band_eq_diagonal_reading dim (c.recBase + measLaChainN we wm W nm nw)
      (na + ℓ) ρ (fun v ↦
        EHGoodPair m ℓ d (bitWord (Nat.testBit v) na)
          (bitWord (fun j ↦ Nat.testBit v (na + j)) ℓ) ∧
        bitWord (Nat.testBit v) na ≠ 0) (by omega)
  convert hb.symm using 1
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only
    congr 1
    apply propext
    have hl := bitWord_subwindow
      (fun j ↦ nat_to_funbool dim i.val (c.recBase + measLaChainN we wm W nm nw + j))
      (na + ℓ) 0 na (by omega)
    simp only [Nat.zero_add] at hl
    rw [hl, bitWord_subwindow _ (na + ℓ) na ℓ (by omega)]
    simp only [Nat.add_assoc]
  · apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> rfl

end SelectedEvent

#verify_clean event_shape
#verify_clean firstWord_shape
#verify_clean secondWord_shape
#verify_clean readStart_shape
#verify_clean readStart_value
#verify_clean word_values
#verify_clean event_holds_iff
#verify_clean eventWidth_value
#verify_clean eventProb_eq_diagonal_of_geometry
#verify_clean eventProb_eq_exponent_band_of_geometry

#verify_clean word_valuesNE
#verify_clean event_holds_iffNE
#verify_clean eventWidth_valueNE
#verify_clean eventProb_eq_diagonal_of_geometryNE
#verify_clean eventProb_eq_exponent_band_of_geometryNE
end FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent
