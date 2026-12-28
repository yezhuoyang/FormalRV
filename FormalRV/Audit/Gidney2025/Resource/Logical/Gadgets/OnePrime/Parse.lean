import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Tail
import FormalRV.Audit.Gidney2025.Semantic.Bindings.Elaboration

/-!
# Gidney2025 resource proof: `gOnePrime`, its parsed body

`onePrimeBody i cb` is the parsed body of `gOnePrime` with `i` and `cb` for its two parameters.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-- The body of `gOnePrime` with `i` and `cb` for its parameters. -/
def onePrimeBody (i cb : GExpr) : Circ :=
  gadget_body% gGadgets "gOnePrime" [i, cb]

theorem gOnePrime_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gOnePrime" = some d
      ∧ d.params = ["i", "cb"] ∧ d.body = onePrimeBody (.var "i") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

theorem onePrimeBody_substE (x y : GExpr) :
    (onePrimeBody (.var "i") (.var "cb")).substE [("i", x), ("cb", y)] = onePrimeBody x y := rfl

end FormalRV.Audit.Gidney2025.ResourceProof
