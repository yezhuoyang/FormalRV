import FormalRV.Shor.EkeraHastad.SourceEvent
import FormalRV.Shor.EkeraHastad.RecoverEvent
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings

/-!
The three actual parsed outcomes use the balanced-residue expression proved in
`SourceEvent`; GE2021's and Cain–Xu's are Ekerå's recoverable-outcome test (`RecoverEvent`). The definition-body pins below discharge that module's lookup
hypothesis. The event pins retain the source parameter expressions and identify
the repeated first-word expression. Record decoding and circuit probabilities
remain separate from this arithmetic equivalence.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SuccessEventBindings

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geTopReq)
open FormalRV.Audit.GidneyEkera2021.HoareGeometry (draftTop)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gTopReq)

theorem cain_bmodAbs_definition :
    cxDefs.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := ["u", "n"]
          second := []
          body := bmodAbsBody "u" "n" }) := rfl

theorem ge_bmodAbs_definition :
    geDefs.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := ["u", "n"]
          second := []
          body := bmodAbsBody "u" "n" }) := rfl

theorem gidney_bmodAbs_definition :
    gDefs.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := ["u", "nMod"]
          second := []
          body := bmodAbsBody "u" "nMod" }) := rfl

/-- Cain–Xu's outcome, as GE2021's: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(ehM, ehL, ehA, ehR0) -
1/2^ehB`. -/
theorem cain_outcomes_is_the_recoverable_test :
    ∃ J K : SExpr,
      cxTopReq.outcomes = .prPred
        (recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0") J K)
        .ge (.sub (.sub (.lit 1) (.app "ehTail" [.var "ehM", .var "ehL", .var "ehA", .var "ehR0"]))
          (.div (.lit 1) (.pow (.lit 2) (.var "ehB")))) := ⟨_, _, rfl⟩

/-- GE2021's outcome: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(ehM, ehL, ehA, ehR0) - 1/2^ehB`. -/
theorem ge_outcomes_is_the_recoverable_test :
    ∃ J K : SExpr,
      geTopReq.outcomes = .prPred
        (recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0") J K)
        .ge (.sub (.sub (.lit 1) (.app "ehTail" [.var "ehM", .var "ehL", .var "ehA", .var "ehR0"]))
          (.div (.lit 1) (.pow (.lit 2) (.var "ehB")))) := ⟨_, _, rfl⟩

/-- This equality is against the exact requested draft's existing source binding. -/
theorem ge_draft_outcomes_is_the_recoverable_test :
    ∃ J K : SExpr,
      draftTop.outcomes = .prPred
        (recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0") J K)
        .ge (.sub (.sub (.lit 1) (.app "ehTail" [.var "ehM", .var "ehL", .var "ehA", .var "ehR0"]))
          (.div (.lit 1) (.pow (.lit 2) (.var "ehB")))) := ⟨_, _, rfl⟩

theorem gidney_outcomes_is_the_nonzero_good_pair_test :
    ∃ J K : SExpr,
      gTopReq.outcomes = .prPred
        (nonzeroGoodPairTest (.sub (.var "mx") (.var "my")) (.var "my")
          (.var "ehLogD") J K)
        .ge (.div (.lit 1) (.lit 8)) := ⟨_, _, rfl⟩

#verify_clean cain_bmodAbs_definition
#verify_clean ge_bmodAbs_definition
#verify_clean gidney_bmodAbs_definition
#verify_clean cain_outcomes_is_the_recoverable_test
#verify_clean ge_outcomes_is_the_recoverable_test
#verify_clean ge_draft_outcomes_is_the_recoverable_test
#verify_clean gidney_outcomes_is_the_nonzero_good_pair_test

end FormalRV.Audit.SuccessEventBindings
