import FormalRV.Audit.IonQ.Semantic.Composition.Contracts
import FormalRV.Shor.DiscreteLog.GoodEvent
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent

/-!
# The outcome clause of `ionq`

The top row's outcome clause is

    Pr[ iqGood(ordR, dlog, nb + 1, w0 + nWin·wWin − nb − 1,
               c[iqRb, iqRb + nb + 1), c[iqRb + nb + 1, iqRb + w0 + nWin·wWin)) ]
      ≥ pGoodNum/pGoodDen

with `iqRb = 2^w0 − 1 + nWin·bAff` the readout's first record.  The event is the parser-expanded
good-pair test (`Shor.DiscreteLog.goodTest`) on the two record words (`source_outcomes`).

* `event_holds_iff`: the parsed event is `Shor.DiscreteLog.Good` on the two decoded words, for
  the group order `ordR` and the logarithm `dlog`.
* `eventProb_eq_band`: its probability is the records' reading probability summed over the good
  words.
* `bound_value`: the bound is the ratio of the two parameters.

The bound is a parameter of the row: the probability of a good pair under the run's masks.  The
paper's figure is its mean over the masks (`Top.iq_top_success`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.IonQ.Driver

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.DiscreteLog
open FormalRV.Audit.IonQ.Semantic.Bindings (iqTop iqDefs)

/-! ## The text -/

/-- The readout's first record. -/
def sRb : SExpr :=
  .add (.sub (.pow (.lit 2) (.var "w0")) (.lit 1)) (.mul (.var "nWin") (.var "bAff"))

/-- The first record of the second outcome. -/
def sMid : SExpr := .add (.add sRb (.var "nb")) (.lit 1)

/-- The record after the readout's last. -/
def sEnd : SExpr := .add (.add sRb (.var "w0")) (.mul (.var "nWin") (.var "wWin"))

/-- The bits of the first outcome. -/
def sN1 : SExpr := .add (.var "nb") (.lit 1)

/-- The bits of the second outcome. -/
def sN2 : SExpr :=
  .sub (.sub (.add (.var "w0") (.mul (.var "nWin") (.var "wWin"))) (.var "nb")) (.lit 1)

/-- The first outcome's records. -/
def firstWord : SExpr := .bandRead .c sRb sMid (.lit 1)

/-- The second outcome's records. -/
def secondWord : SExpr := .bandRead .c sMid sEnd (.lit 1)

/-- The good-pair event on the two outcome words. -/
def iqEvent : SProp' := goodTest (.var "ordR") (.var "dlog") sN1 sN2 firstWord secondWord

/-- The bound: the ratio of the row's two parameters. -/
def iqBound : SExpr := .div (.var "pGoodNum") (.var "pGoodDen")

/-- **The parsed outcome clause.** -/
theorem source_outcomes : iqTop.outcomes = .prPred iqEvent .ge iqBound := rfl

/-! ## The operands -/

section Values

variable (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)

theorem sRb_value (hv : ∀ s, s ≠ "t" → c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF de F c sRb = ((iqRb v : ℕ) : ℂ) := by
  have x : ∀ s, s ≠ "t" → SExpr.evalF de F c (.var s) = ((v s : ℕ) : ℂ) :=
    fun s hs ↦ by rw [evalF_var_any, hv s hs]
  exact evalF_add_nat de F c _ _ _ _
    (evalF_sub_nat de F c _ _ (2 ^ v "w0") 1 (Nat.one_le_two_pow)
      (evalF_two_pow de F c _ _ (x "w0" (by decide))) (evalF_lit_any de F c 1))
    (evalF_mul_nat de F c _ _ _ _ (x "nWin" (by decide)) (x "bAff" (by decide)))

theorem sMid_value (hv : ∀ s, s ≠ "t" → c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF de F c sMid = ((iqRb v + iqNA v : ℕ) : ℂ) := by
  have h := evalF_add_nat de F c _ _ _ _
    (evalF_add_nat de F c _ _ _ _ (sRb_value de F c v hv)
      (show SExpr.evalF de F c (.var "nb") = ((v "nb" : ℕ) : ℂ) by
        rw [evalF_var_any, hv "nb" (by decide)]))
    (evalF_lit_any de F c 1)
  rw [show iqRb v + iqNA v = iqRb v + v "nb" + 1 from (Nat.add_assoc _ _ _).symm]
  exact h

theorem sEnd_value (hv : ∀ s, s ≠ "t" → c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF de F c sEnd = ((iqRb v + iqNE v : ℕ) : ℂ) := by
  have x : ∀ s, s ≠ "t" → SExpr.evalF de F c (.var s) = ((v s : ℕ) : ℂ) :=
    fun s hs ↦ by rw [evalF_var_any, hv s hs]
  have h := evalF_add_nat de F c _ _ _ _
    (evalF_add_nat de F c _ _ _ _ (sRb_value de F c v hv) (x "w0" (by decide)))
    (evalF_mul_nat de F c _ _ _ _ (x "nWin" (by decide)) (x "wWin" (by decide)))
  rw [show iqRb v + iqNE v = iqRb v + v "w0" + v "nWin" * v "wWin" from
    (Nat.add_assoc _ _ _).symm]
  exact h

theorem sN1_value (hv : ∀ s, s ≠ "t" → c.lookupVar s = (v s : ℂ)) :
    SExpr.evalF de F c sN1 = ((iqNA v : ℕ) : ℂ) :=
  evalF_add_nat de F c _ _ _ _
    (show SExpr.evalF de F c (.var "nb") = ((v "nb" : ℕ) : ℂ) by
      rw [evalF_var_any, hv "nb" (by decide)])
    (evalF_lit_any de F c 1)

theorem sN2_value (hv : ∀ s, s ≠ "t" → c.lookupVar s = (v s : ℂ))
    (hn2 : v "nb" + 2 ≤ iqNE v) :
    SExpr.evalF de F c sN2 = ((iqNE v - iqNA v : ℕ) : ℂ) := by
  have x : ∀ s, s ≠ "t" → SExpr.evalF de F c (.var s) = ((v s : ℕ) : ℂ) :=
    fun s hs ↦ by rw [evalF_var_any, hv s hs]
  have hNE : SExpr.evalF de F c (.add (.var "w0") (.mul (.var "nWin") (.var "wWin"))) =
      ((iqNE v : ℕ) : ℂ) :=
    evalF_add_nat de F c _ _ _ _ (x "w0" (by decide))
      (evalF_mul_nat de F c _ _ _ _ (x "nWin" (by decide)) (x "wWin" (by decide)))
  have h := evalF_sub_nat de F c _ _ (iqNE v - v "nb") 1 (by omega)
    (evalF_sub_nat de F c _ _ (iqNE v) (v "nb") (by omega) hNE (x "nb" (by decide)))
    (evalF_lit_any de F c 1)
  rw [show iqNE v - iqNA v = iqNE v - v "nb" - 1 from (Nat.sub_sub _ _ _).symm]
  exact h

end Values

/-! ## The event -/

section Event

open scoped Classical
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.QParamSpec.BasisReadoutEvent (evalF_bandRead_eq_bitWord
  eventProbAtWidth_eq_diagonal_reading selected_band_eq_diagonal_reading bitWord_subwindow)

/-- A bound variable `t` does not change the point's values. -/
theorem lookup_withT (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (i : ℕ) : ∀ s, s ≠ "t" → (c.withVar "t" (i : ℂ)).lookupVar s = (v s : ℂ) := by
  intro s hs
  rw [← hv s]
  simp [Ctx.withVar, Ctx.lookupVar, Ne.symm hs]

/-- **The parsed event is the good pair** on the two decoded outcome words. -/
theorem event_holds_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hn2 : v "nb" + 2 ≤ iqNE v) :
    SProp'.holds iqDefs F c iqEvent ↔
      Good (v "ordR") (v "dlog") (iqNA v) (iqNE v - iqNA v)
        (bitWord (fun j ↦ c.regs (iqRb v + j)) (iqNA v),
          bitWord (fun j ↦ c.regs (iqRb v + iqNA v + j)) (iqNE v - iqNA v)) := by
  have hNA : iqNA v = v "nb" + 1 := rfl
  have ht := lookup_withT c v hv
  refine holds_goodTest_iff iqDefs F c _ _ _ _ _ _ (v "ordR") (v "dlog") (iqNA v)
    (iqNE v - iqNA v) _ _ (by rw [evalF_var_any, hv]) (fun i ↦ by rw [evalF_var_any, ht i _ (by decide)])
    (fun i ↦ by rw [evalF_var_any, ht i _ (by decide)])
    (fun i ↦ sN1_value iqDefs F _ v (ht i)) (fun i ↦ sN2_value iqDefs F _ v (ht i) hn2)
    (fun i ↦ ?_) (fun i ↦ ?_)
  · exact evalF_bandRead_eq_bitWord iqDefs F _ .c sRb sMid (iqRb v) (iqNA v)
      (sRb_value iqDefs F _ v (ht i)) (sMid_value iqDefs F _ v (ht i))
  · refine evalF_bandRead_eq_bitWord iqDefs F _ .c sMid sEnd (iqRb v + iqNA v)
      (iqNE v - iqNA v) (sMid_value iqDefs F _ v (ht i)) ?_
    rw [sEnd_value iqDefs F _ v (ht i)]
    congr 1
    omega

/-- The event's observation window ends after the readout's records. -/
theorem eventWidth_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hn2 : v "nb" + 2 ≤ iqNE v) :
    eventWidth iqDefs F c iqEvent = iqRb v + iqNE v := by
  have hNA : iqNA v = v "nb" + 1 := rfl
  have hm := sMid_value iqDefs F c v (fun s _ ↦ hv s)
  have he := sEnd_value iqDefs F c v (fun s _ ↦ hv s)
  simp only [eventWidth, iqEvent, goodTest, nearLow, nearHigh, firstWord, secondWord, sN1, sN2,
    SProp'.cBands, SExpr.cBands, List.map, List.foldl, List.append_nil, List.nil_append,
    List.cons_append, beq_self_eq_true, ite_true, hm, he, toN_natCast]
  have h1 : iqRb v + iqNA v ≤ iqRb v + iqNE v := by omega
  simp [Nat.max_eq_right h1]

/-- **The probability of the event is the records' reading probability, summed over the good
words.** -/
theorem eventProb_eq_band (F : Nat) (c : Ctx) (dim : Nat) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hn2 : v "nb" + 2 ≤ iqNE v)
    (hfit : c.recBase + iqRb v + iqNE v ≤ dim) (ρ : DensityMat dim) :
    eventProb iqDefs F c dim ρ iqEvent =
      ∑ x ∈ Finset.range (2 ^ (iqNA v + (iqNE v - iqNA v))),
        if Good (v "ordR") (v "dlog") (iqNA v) (iqNE v - iqNA v)
            (bitWord (Nat.testBit x) (iqNA v),
              bitWord (fun j ↦ Nat.testBit x (iqNA v + j)) (iqNE v - iqNA v))
        then bandReadsProb dim
          ((List.range (iqNA v + (iqNE v - iqNA v))).map (fun j ↦ c.recBase + iqRb v + j)) x ρ
        else 0 := by
  have hNA : iqNA v = v "nb" + 1 := rfl
  have hwidth := eventWidth_value F c v hv hn2
  rw [eventProb, hwidth, eventProbAtWidth_eq_diagonal_reading iqDefs F c dim _ ρ iqEvent
    (by omega), selected_band_eq_diagonal_reading dim (c.recBase + iqRb v)
    (iqNA v + (iqNE v - iqNA v)) ρ _ (by omega)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  rw [event_holds_iff F { c with
      regs := Nat.testBit (bitWord (fun j ↦ nat_to_funbool dim i.val (c.recBase + j))
        (iqRb v + iqNE v)) } v hv hn2]
  dsimp only
  rw [bitWord_subwindow _ _ (iqRb v) (iqNA v) (by omega),
    bitWord_subwindow _ _ (iqRb v + iqNA v) (iqNE v - iqNA v) (by omega)]
  have hl := bitWord_subwindow (fun j ↦ nat_to_funbool dim i.val (c.recBase + iqRb v + j))
    (iqNA v + (iqNE v - iqNA v)) 0 (iqNA v) (by omega)
  simp only [Nat.zero_add] at hl
  rw [hl, bitWord_subwindow _ (iqNA v + (iqNE v - iqNA v)) (iqNA v) (iqNE v - iqNA v) (by omega)]
  simp only [Nat.add_assoc]

/-- The bound is the ratio of the two parameters. -/
theorem bound_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    (SExpr.evalF iqDefs F c iqBound).re = (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) := by
  unfold iqBound
  rw [evalF_div_any, evalF_var_any, evalF_var_any, hv, hv]
  rw [show ((v "pGoodNum" : ℕ) : ℂ) / ((v "pGoodDen" : ℕ) : ℂ) =
    (((v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

end Event

#verify_clean source_outcomes
#verify_clean event_holds_iff
#verify_clean eventWidth_value
#verify_clean eventProb_eq_band
#verify_clean bound_value

end FormalRV.Audit.IonQ.Driver
