import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.SuccessEventBindings
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.Verifier.ProofGate

/-!
# The recoverable event over the readout records from `readBase`

The outcome text of Zhou2025's and Jacinto2026's top rows (GE2021's, with the readout records at
`readBase`): `Pr[ ehRecoverable(ehM, ehL, ehD, ehA, ehR0, c[readBase, readBase + nA),
c[readBase + nA, readBase + nA + ehL)) ]`.  `event_holds_iff`: the parsed event is Ekerå's
`Recoverable` on the two decoded record words; `eventProb_eq_band`: its probability is the
records' reading probability summed over the recoverable words.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.ReadBaseEvent

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs)

/-- The first exponent register's records, `c[readBase, readBase + nA)`. -/
def firstWord : SExpr := .bandRead .c (.var "readBase") (.add (.var "readBase") (.var "nA")) (.lit 1)

/-- The second register's records, `c[readBase + nA, readBase + nA + ehL)`. -/
def secondWord : SExpr :=
  .bandRead .c (.add (.var "readBase") (.var "nA"))
    (.add (.add (.var "readBase") (.var "nA")) (.var "ehL")) (.lit 1)

/-- The recoverable event of Ekerå's lattice step on the two exponent words. -/
def eventRec : SProp' :=
  recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0") firstWord
    secondWord

/-- The event's observation window ends after the two exponent-record bands. -/
theorem eventWidth_value (fuel : Nat) (c : Ctx) (rb na nb : Nat)
    (hrb : c.lookupVar "readBase" = (rb : ℂ)) (hna : c.lookupVar "nA" = (na : ℂ))
    (hL : c.lookupVar "ehL" = (nb : ℂ)) :
    eventWidth geDefs fuel c eventRec = rb + na + nb := by
  simp [eventWidth, eventRec, recoverableTest, firstWord, secondWord, SProp'.cBands,
    SExpr.cBands, evalF_add_any, evalF_var_any, hrb, hna, hL, ← Nat.cast_add,
    FormalRV.QParamSpec.BasisRail.toN_cast]

section Event

open scoped Classical
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.QParamSpec.BasisReadoutEvent (evalF_bandRead_eq_bitWord
  eventProbAtWidth_eq_diagonal_reading selected_band_eq_diagonal_reading bitWord_subwindow)
open FormalRV.Shor.EkeraHastad.RecoverEvent (Scope holds_recoverableTest_iff)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable)
open FormalRV.Audit.SuccessEventBindings (ge_bmodAbs_definition)

/-- The two exponent words decode their record slots, `[readBase, readBase + nA)` and
`[readBase + nA, readBase + nA + ehL)`. -/
theorem word_values (de : DefEnv) (F : Nat) (c : Ctx) (rb na nb : Nat)
    (hrb : c.lookupVar "readBase" = (rb : ℂ)) (hna : c.lookupVar "nA" = (na : ℂ))
    (hL : c.lookupVar "ehL" = (nb : ℂ)) :
    SExpr.evalF de F c firstWord = (bitWord (fun j ↦ c.regs (rb + j)) na : ℂ) ∧
      SExpr.evalF de F c secondWord = (bitWord (fun j ↦ c.regs (rb + na + j)) nb : ℂ) := by
  have hs : SExpr.evalF de F c (.var "readBase") = (rb : ℂ) := by rw [evalF_var_any, hrb]
  have ha : SExpr.evalF de F c (.add (.var "readBase") (.var "nA")) = ((rb + na : Nat) : ℂ) := by
    rw [evalF_add_any, evalF_var_any, evalF_var_any, hrb, hna, Nat.cast_add]
  have hb : SExpr.evalF de F c (.add (.add (.var "readBase") (.var "nA")) (.var "ehL")) =
      ((rb + na + nb : Nat) : ℂ) := by
    rw [evalF_add_any, ha, evalF_var_any, hL]
    push_cast
    ring
  exact ⟨evalF_bandRead_eq_bitWord de F c .c _ _ rb na hs ha,
    evalF_bandRead_eq_bitWord de F c .c _ _ (rb + na) nb ha hb⟩

/-- ★★ **The parsed recoverable event is `Recoverable` on its two decoded words.** -/
theorem event_holds_iff (F : Nat) (c : Ctx) (rb na m ℓ d A r : Nat)
    (hrb : c.lookupVar "readBase" = (rb : ℂ)) (hna : c.lookupVar "nA" = (na : ℂ))
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hA : c.lookupVar "ehA" = (A : ℂ))
    (hR : c.lookupVar "ehR0" = (r : ℂ)) :
    SProp'.holds geDefs (F + 6) c eventRec ↔
      Recoverable ℓ m d A r (bitWord (fun j ↦ c.regs (rb + j)) na)
        (bitWord (fun j ↦ c.regs (rb + na + j)) ℓ) := by
  have hsc : ∀ c', Scope c c' → ∀ s, s ≠ "a" →
      c'.lookupVar s = c.lookupVar s ∧ c'.regs = c.regs := by
    intro c' hc s hs
    rcases hc with rfl | ⟨i, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨by simp [Ctx.withVar, Ctx.lookupVar, Ne.symm hs], rfl⟩
  have hv : ∀ c', Scope c c' → ∀ (s : String) (x : Nat), s ≠ "a" → c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs f c' (.var s) =
        (x : ℂ) := by
    intro c' hc s x hs h f
    rw [evalF_var_any, (hsc c' hc s hs).1, h]
  have hw : ∀ c', Scope c c' →
      SExpr.evalF FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs (F + 5) c' firstWord =
          (bitWord (fun j ↦ c.regs (rb + j)) na : ℂ) ∧
        SExpr.evalF FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs (F + 5) c' secondWord =
          (bitWord (fun j ↦ c.regs (rb + na + j)) ℓ : ℂ) := by
    intro c' hc
    have e := fun s (hs : s ≠ "a") ↦ (hsc c' hc s hs).1
    have h := word_values FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs (F + 5) c' rb na ℓ
      (by rw [e _ (by decide)]; exact hrb) (by rw [e _ (by decide)]; exact hna)
      (by rw [e _ (by decide)]; exact hL)
    rw [(hsc c' hc "nA" (by decide)).2] at h
    exact h
  apply holds_recoverableTest_iff FormalRV.Audit.GidneyEkera2021.ResourceProof.geDefs (F + 5) c
    "u" "n" (by decide) _ _ _ _ _ _ _ m ℓ d A r _ _ ge_bmodAbs_definition
  · exact fun c' hc ↦ hv c' hc "ehM" m (by decide) hM _
  · exact fun c' hc ↦ hv c' hc "ehL" ℓ (by decide) hL _
  · exact fun c' hc ↦ (hw c' hc).1
  · exact hv c (Or.inl rfl) "ehD" d (by decide) hD _
  · exact (hw c (Or.inl rfl)).2
  · exact hv c (Or.inl rfl) "ehA" A (by decide) hA _
  · exact fun c' hc ↦ hv c' hc "ehR0" r (by decide) hR _

/-- ★★ **The recoverable event's probability is the readout records' reading probability,
summed over the recoverable words.** -/
theorem eventProb_eq_band (F : Nat) (c : Ctx) (dim rb na m ℓ d A r : Nat)
    (hrb : c.lookupVar "readBase" = (rb : ℂ)) (hna : c.lookupVar "nA" = (na : ℂ))
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hD : c.lookupVar "ehD" = (d : ℂ)) (hA : c.lookupVar "ehA" = (A : ℂ))
    (hR : c.lookupVar "ehR0" = (r : ℂ)) (hfit : c.recBase + rb + na + ℓ ≤ dim)
    (ρ : DensityMat dim) :
    eventProb geDefs (F + 6) c dim ρ eventRec =
      ∑ v ∈ Finset.range (2 ^ (na + ℓ)),
        if Recoverable ℓ m d A r (bitWord (Nat.testBit v) na)
            (bitWord (fun j ↦ Nat.testBit v (na + j)) ℓ)
        then bandReadsProb dim ((List.range (na + ℓ)).map (fun j ↦ c.recBase + rb + j)) v ρ
        else 0 := by
  have hwidth := eventWidth_value (F + 6) c rb na ℓ hrb hna hL
  rw [eventProb, hwidth, eventProbAtWidth_eq_diagonal_reading geDefs (F + 6) c dim _ ρ eventRec
    (by omega), selected_band_eq_diagonal_reading dim (c.recBase + rb) (na + ℓ) ρ _ (by omega)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  rw [event_holds_iff F { c with
      regs := Nat.testBit (bitWord (fun j ↦ nat_to_funbool dim i.val (c.recBase + j))
        (rb + na + ℓ)) } rb na m ℓ d A r hrb hna hM hL hD hA hR]
  dsimp only
  rw [bitWord_subwindow _ _ rb na (by omega), bitWord_subwindow _ _ (rb + na) ℓ (by omega)]
  have hl := bitWord_subwindow (fun j ↦ nat_to_funbool dim i.val (c.recBase + rb + j)) (na + ℓ) 0 na
    (by omega)
  simp only [Nat.zero_add] at hl
  rw [hl, bitWord_subwindow _ (na + ℓ) na ℓ (by omega)]
  simp only [Nat.add_assoc]

end Event


#verify_clean eventWidth_value
#verify_clean word_values
#verify_clean event_holds_iff
#verify_clean eventProb_eq_band

end FormalRV.Audit.ReadBaseEvent
