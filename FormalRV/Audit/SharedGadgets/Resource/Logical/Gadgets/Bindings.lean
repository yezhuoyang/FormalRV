import FormalRV.QParamSpec.Basis.Rail

/-!
# GE2021 resource lane: program bindings, contexts, parse pins and cost witnesses: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings` that read no program:
`hadamardsCost`. GidneyEkera2021 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings` keeps the rows that read `GE2021.prog`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §4 The cost witnesses — read off the frozen leaf costs -/

/-- `n` Hadamards: `hCtrlCost 0 = some { cliff := 1 }`. -/
def hadamardsCost (n : Nat) : Cost := { cliff := n }

end FormalRV.Audit.GidneyEkera2021.ResourceProof
