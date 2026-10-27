import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.EkeraHastad.RecoverEvent

/-!
# The recoverable event over the records at `readBase`

The outcome text of Zhou2025's and Jacinto2026's top rows reads two record words,
`c[readBase, readBase + nA)` (`firstWord`) and `c[readBase + nA, readBase + nA + ehL)` (`secondWord`), and
tests them with Ekerå's recoverable test (`eventRec`); `word_values` evaluates the words. Read with
GidneyEkera2021's definitions, the event's meaning and probability are
`GidneyEkera2021/Semantic/Readout/Outcomes/ReadBaseEvent`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.ReadBaseEvent

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest)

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

section Event

open scoped Classical
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.QParamSpec.BasisReadoutEvent (evalF_bandRead_eq_bitWord
  eventProbAtWidth_eq_diagonal_reading selected_band_eq_diagonal_reading bitWord_subwindow)
open FormalRV.Shor.EkeraHastad.RecoverEvent (Scope holds_recoverableTest_iff)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable)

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

end Event

#verify_clean word_values

end FormalRV.Audit.ReadBaseEvent
