import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Shor.EkeraHastad.RecoverEvent
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct

/-!
# Gidney2025's parsed success event

The parsed `bmodAbs` definition of `Gidney2025.prog` is the balanced-residue expression of
`FormalRV.Shor.EkeraHastad.SourceEvent` (`gidney_bmodAbs_definition`), and its top `outcomes` row is the
nonzero good-pair test with bound `1/8` (`gidney_outcomes_is_the_nonzero_good_pair_test`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.SuccessEventBindings

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gTopReq)

theorem gidney_bmodAbs_definition :
    gDefs.find? (fun p => p.1 == "bmodAbs") =
      some ("bmodAbs",
        { params := ["u", "nMod"]
          second := []
          body := bmodAbsBody "u" "nMod" }) := rfl

theorem gidney_outcomes_is_the_nonzero_good_pair_test :
    ∃ J K : SExpr,
      gTopReq.outcomes = .prPred
        (nonzeroGoodPairTest (.sub (.var "mx") (.var "my")) (.var "my")
          (.var "ehLogD") J K)
        .ge (.div (.lit 1) (.lit 8)) := ⟨_, _, rfl⟩

#verify_clean gidney_bmodAbs_definition
#verify_clean gidney_outcomes_is_the_nonzero_good_pair_test

end FormalRV.Audit.SuccessEventBindings
