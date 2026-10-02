import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.HoareReadoutEvent
import FormalRV.Shor.EkeraHastad.RecoverEvent

/-!
# GE2021's recoverable readout event

The top `outcomes` reads Ekerå's recoverable event on the two exponent words,
`ehRecoverable(ehM, ehL, ehD, ehA, ehR0, c[…, … + nA), c[… + nA, … + nA + ehL))`, which the parser
expands to `eventRec`. It holds exactly when the decoded words are `Recover.Recoverable`
(`event_holds_iffRec`), and its probability is the exponent band's reading probability summed
over the recoverable words (`eventProb_eq_exponent_band_of_geometryRec`).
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
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest Scope holds_recoverableTest_iff
  ehTailBody evalF_ehTail)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.Audit.SuccessEventBindings (ge_bmodAbs_definition)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geTopReq measLaChainN)

/-- the recoverable event of Ekerå's lattice step on the two exponent words -/
def eventRec : SProp' :=
  recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0")
    firstWord secondWordNE

/-- the outcome's bound, `1 - ehTail(ehM, ehL, ehA, ehR0) - 1/2^ehB`, as the reader parses it -/
def recBound : SExpr :=
  .sub (.sub (.lit 1) (.app "ehTail" [.var "ehM", .var "ehL", .var "ehA", .var "ehR0"]))
    (.div (.lit 1) (.pow (.lit 2) (.var "ehB")))

/-- ★ GE2021's top `outcomes`: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(…) - 1/2^ehB` -/
theorem outcomes_shapeRec : geTopReq.outcomes = .prPred eventRec .ge recBound := rfl

theorem ge_ehTail_definition : geDefs.find? (fun p => p.1 == "ehTail") =
    some ("ehTail",
      { params := ["m", "l", "A", "r"]
        second := []
        body := ehTailBody "m" "l" "A" "r" }) := rfl

/-- ★★ The parsed bound is `1 − ehTail − 1/2^B`. -/
theorem recBound_value (F : Nat) (c : Ctx) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ)) :
    (SExpr.evalF geDefs (F + 1) c recBound).re = 1 - ehTail ℓ m A r - 1 / 2 ^ B := by
  have ht := evalF_ehTail geDefs F c _ _ _ _ m ℓ A r h5 ge_ehTail_definition
    (by rw [evalF_var_any, hM]) (by rw [evalF_var_any, hL]) (by rw [evalF_var_any, hA])
    (by rw [evalF_var_any, hR])
  have hp : SExpr.evalF geDefs (F + 1) c (.pow (.lit 2) (.var "ehB")) = ((2 : ℂ) ^ B) := by
    rw [evalF_pow_any, evalF_lit_any, evalF_var_any, hB, toI_natCast, zpow_natCast]
    norm_num
  have hd : SExpr.evalF geDefs (F + 1) c (.div (.lit 1) (.pow (.lit 2) (.var "ehB"))) =
      1 / (2 : ℂ) ^ B := by
    simp only [SExpr.evalF] at hp ⊢
    rw [hp]
    norm_num
  unfold recBound
  rw [evalF_sub_any, evalF_sub_any, evalF_lit_any, ht, hd]
  have h1 : (1 : ℂ) / (2 : ℂ) ^ B = ((1 / 2 ^ B : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  simp

/-- The bound variable `a` of the test shadows no name the words or parameters read. -/
private theorem scope_lookup (c c' : Ctx) (hc : Scope c c') (s : String) (hs : s ≠ "a") :
    c'.lookupVar s = c.lookupVar s ∧ c'.regs = c.regs := by
  rcases hc with rfl | ⟨i, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨by simp [Ctx.withVar, Ctx.lookupVar, Ne.symm hs], rfl⟩

/-- ★★ **GE2021's parsed recoverable event is `Recoverable` on its two decoded words.** -/
theorem event_holds_iffRec (F : Nat) (c : Ctx) (we wm W nm nw na m ℓ d A r : Nat)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hM : c.lookupVar "ehM" = (m : ℂ))
    (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hD : c.lookupVar "ehD" = (d : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ))
    (hR : c.lookupVar "ehR0" = (r : ℂ)) :
    SProp'.holds geDefs (F + 6) c eventRec ↔
      Recoverable ℓ m d A r
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + j)) na)
        (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + na + j)) ℓ) := by
  have hv : ∀ c', Scope c c' → ∀ (s : String) (x : Nat), s ≠ "a" → c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF geDefs f c' (.var s) = (x : ℂ) := by
    intro c' hc s x hs h f
    rw [evalF_var_any, (scope_lookup c c' hc s hs).1, h]
  have hw : ∀ c', Scope c c' →
      SExpr.evalF geDefs (F + 5) c' firstWord =
          (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + j)) na : ℂ) ∧
        SExpr.evalF geDefs (F + 5) c' secondWordNE =
          (bitWord (fun j ↦ c.regs (measLaChainN we wm W nm nw + na + j)) ℓ : ℂ) := by
    intro c' hc
    have e := fun s (hs : s ≠ "a") ↦ (scope_lookup c c' hc s hs).1
    have h := word_valuesNE F c' we wm W nm nw na ℓ
      (by rw [e _ (by decide)]; exact hwe) (by rw [e _ (by decide)]; exact hwm)
      (by rw [e _ (by decide)]; exact hW) (by rw [e _ (by decide)]; exact hnm)
      (by rw [e _ (by decide)]; exact hnw) (by rw [e _ (by decide)]; exact hna)
      (by rw [e _ (by decide)]; exact hL)
    rw [(scope_lookup c c' hc "nA" (by decide)).2] at h
    exact h
  apply holds_recoverableTest_iff geDefs (F + 5) c "u" "n" (by decide) _ _ _ _ _ _ _
    m ℓ d A r _ _ ge_bmodAbs_definition
  · exact fun c' hc ↦ hv c' hc "ehM" m (by decide) hM _
  · exact fun c' hc ↦ hv c' hc "ehL" ℓ (by decide) hL _
  · exact fun c' hc ↦ (hw c' hc).1
  · exact hv c (Or.inl rfl) "ehD" d (by decide) hD _
  · exact (hw c (Or.inl rfl)).2
  · exact hv c (Or.inl rfl) "ehA" A (by decide) hA _
  · exact fun c' hc ↦ hv c' hc "ehR0" r (by decide) hR _

/-- The recoverable event's observation window ends after the two exponent-record bands. -/
theorem eventWidth_valueRec (F : Nat) (c : Ctx) (we wm W nm nw na nb : Nat)
    (hwe : c.lookupVar "wExp" = (we : ℂ))
    (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (W : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
    (hna : c.lookupVar "nA" = (na : ℂ))
    (hL : c.lookupVar "ehL" = (nb : ℂ)) :
    eventWidth geDefs (F + 5) c eventRec = measLaChainN we wm W nm nw + na + nb := by
  have hs := readStart_value F c we wm W nm nw hwe hwm hW hnm hnw
  rw [readStart_shape] at hs
  simp [eventWidth, eventRec, recoverableTest, firstWord_shape, secondWordNE,
    readStart_shape, SProp'.cBands, SExpr.cBands, evalF_add_any, evalF_var_any, hs, hna, hL,
    ← Nat.cast_add, FormalRV.QParamSpec.BasisRail.toN_cast]

section SelectedEvent

variable (F : Nat) (c : Ctx) (dim we wm W nm nw na m ℓ d A r : Nat)
variable (hwe : c.lookupVar "wExp" = (we : ℂ))
variable (hwm : c.lookupVar "wMul" = (wm : ℂ))
variable (hW : c.lookupVar "W" = (W : ℂ))
variable (hnm : c.lookupVar "numMults" = (nm : ℂ))
variable (hnw : c.lookupVar "numWinMul" = (nw : ℂ))
variable (hna : c.lookupVar "nA" = (na : ℂ))
variable (hM : c.lookupVar "ehM" = (m : ℂ))
variable (hL : c.lookupVar "ehL" = (ℓ : ℂ))
variable (hD : c.lookupVar "ehD" = (d : ℂ))
variable (hA : c.lookupVar "ehA" = (A : ℂ))
variable (hR : c.lookupVar "ehR0" = (r : ℂ))
variable (hfit : c.recBase + measLaChainN we wm W nm nw + na + ℓ ≤ dim)

include hwe hwm hW hnm hnw hna hM hL hD hA hR hfit

/-- The recoverable event's probability, read on the physical basis. -/
theorem eventProb_eq_diagonal_of_geometryRec (ρ : DensityMat dim) :
    eventProb geDefs (F + 6) c dim ρ eventRec = ∑ i : Fin (2 ^ dim),
      if Recoverable ℓ m d A r
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + measLaChainN we wm W nm nw + j)) na)
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + measLaChainN we wm W nm nw + na + j)) ℓ)
      then ρ i i else 0 := by
  have hwidth := eventWidth_valueRec (F + 1) c we wm W nm nw na ℓ
    hwe hwm hW hnm hnw hna hL
  rw [eventProb, hwidth, eventProbAtWidth_eq_diagonal_reading
    geDefs (F + 6) c dim _ ρ eventRec (by omega)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  rw [event_holds_iffRec F { c with
      regs := Nat.testBit (bitWord (fun j ↦ nat_to_funbool dim i.val (c.recBase + j))
        (measLaChainN we wm W nm nw + na + ℓ)) } we wm W nm nw na m ℓ d A r
    hwe hwm hW hnm hnw hna hM hL hD hA hR]
  rw [bitWord_subwindow _ _ (measLaChainN we wm W nm nw) na (by omega),
    bitWord_subwindow _ _ (measLaChainN we wm W nm nw + na) ℓ (by omega)]
  simp only [Nat.add_assoc]

/-- ★★ **The recoverable event's probability is the exponent band's reading probability, summed
over the recoverable words.** -/
theorem eventProb_eq_exponent_band_of_geometryRec (ρ : DensityMat dim) :
    eventProb geDefs (F + 6) c dim ρ eventRec =
      ∑ v ∈ Finset.range (2 ^ (na + ℓ)),
        if Recoverable ℓ m d A r (bitWord (Nat.testBit v) na)
            (bitWord (fun j ↦ Nat.testBit v (na + j)) ℓ)
        then bandReadsProb dim ((List.range (na + ℓ)).map
          (fun j ↦ c.recBase + measLaChainN we wm W nm nw + j)) v ρ else 0 := by
  rw [eventProb_eq_diagonal_of_geometryRec F c dim we wm W nm nw na m ℓ d A r
    hwe hwm hW hnm hnw hna hM hL hD hA hR hfit]
  have hb := selected_band_eq_diagonal_reading dim (c.recBase + measLaChainN we wm W nm nw)
      (na + ℓ) ρ (fun v ↦
        Recoverable ℓ m d A r (bitWord (Nat.testBit v) na)
          (bitWord (fun j ↦ Nat.testBit v (na + j)) ℓ)) (by omega)
  convert hb.symm using 1
  apply Finset.sum_congr rfl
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

end SelectedEvent

#verify_clean outcomes_shapeRec
#verify_clean recBound_value
#verify_clean event_holds_iffRec
#verify_clean eventWidth_valueRec
#verify_clean eventProb_eq_diagonal_of_geometryRec
#verify_clean eventProb_eq_exponent_band_of_geometryRec

end FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent