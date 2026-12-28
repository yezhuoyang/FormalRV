import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.Shor.EkeraHastad.RecoverEvent
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct

/-!
# CainXu2026's parsed success event

The parsed `bmodAbs` definition of `CainXu2026.prog` is the balanced-residue expression of
`FormalRV.Shor.EkeraHastad.SourceEvent` (`cain_bmodAbs_definition`), and its top `outcomes` row is
Ekerå's recoverable-outcome test (`cain_outcomes_is_the_recoverable_test`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.SuccessEventBindings

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)

theorem cain_bmodAbs_definition :
    cxDefs.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := ["u", "n"]
          second := []
          body := bmodAbsBody "u" "n" }) := rfl

/-- Cain–Xu's outcome, as GE2021's: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(ehM, ehL, ehA, ehR0) -
1/2^ehB`. -/
theorem cain_outcomes_is_the_recoverable_test :
    ∃ J K : SExpr,
      cxTopReq.outcomes = .prPred
        (recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0") J K)
        .ge (.sub (.sub (.lit 1) (.app "ehTail" [.var "ehM", .var "ehL", .var "ehA", .var "ehR0"]))
          (.div (.lit 1) (.pow (.lit 2) (.var "ehB")))) := ⟨_, _, rfl⟩

#verify_clean cain_bmodAbs_definition
#verify_clean cain_outcomes_is_the_recoverable_test

end FormalRV.Audit.SuccessEventBindings
