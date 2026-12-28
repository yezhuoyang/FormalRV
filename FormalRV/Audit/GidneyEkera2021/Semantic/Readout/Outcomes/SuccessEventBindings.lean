import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.EkeraHastad.RecoverEvent
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct

/-!
# GidneyEkera2021's parsed success event

The parsed `bmodAbs` definition of `GE2021.prog` is the balanced-residue expression of
`FormalRV.Shor.EkeraHastad.SourceEvent` (`ge_bmodAbs_definition`), and GE2021's top `outcomes` row,
and that of the requested draft, is Ekerå's recoverable-outcome test
(`ge_outcomes_is_the_recoverable_test`, `ge_readoutTop_outcomes_is_the_recoverable_test`).
`HoareReadoutEvent` and `ReadBaseEvent` discharge their lookups with them.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SuccessEventBindings

open FormalRV.QParamSpec
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geTopReq)
open FormalRV.Audit.GidneyEkera2021.HoareGeometry (readoutTopRow)

theorem ge_bmodAbs_definition :
    geDefs.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := ["u", "n"]
          second := []
          body := bmodAbsBody "u" "n" }) := rfl

/-- GE2021's outcome: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(ehM, ehL, ehA, ehR0) - 1/2^ehB`. -/
theorem ge_outcomes_is_the_recoverable_test :
    ∃ J K : SExpr,
      geTopReq.outcomes = .prPred
        (recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0") J K)
        .ge (.sub (.sub (.lit 1) (.app "ehTail" [.var "ehM", .var "ehL", .var "ehA", .var "ehR0"]))
          (.div (.lit 1) (.pow (.lit 2) (.var "ehB")))) := ⟨_, _, rfl⟩

/-- This equality is against the exact requested draft's existing source binding. -/
theorem ge_readoutTop_outcomes_is_the_recoverable_test :
    ∃ J K : SExpr,
      readoutTopRow.outcomes = .prPred
        (recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0") J K)
        .ge (.sub (.sub (.lit 1) (.app "ehTail" [.var "ehM", .var "ehL", .var "ehA", .var "ehR0"]))
          (.div (.lit 1) (.pow (.lit 2) (.var "ehB")))) := ⟨_, _, rfl⟩

#verify_clean ge_bmodAbs_definition
#verify_clean ge_outcomes_is_the_recoverable_test
#verify_clean ge_readoutTop_outcomes_is_the_recoverable_test

end FormalRV.Audit.SuccessEventBindings
