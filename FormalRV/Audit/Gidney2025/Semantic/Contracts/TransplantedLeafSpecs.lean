import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.Verifier.ProofGate

/-!
# Leaf source bindings

This module binds the actual leaf source rows of `Gidney2025.prog`: the spec block of `powerProduct`
(`g25PowerProductReq`, with `powerProduct_has_both_state_columns`) and the define table the leaf rows
are evaluated in (`Row.gDefsHere`). The product row itself is proved in `HoareLeafContracts`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.TransplantedLeafSpecs

open FormalRV.QParamSpec.QParamSpec

qparmspec_def g25PowerProductReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "powerProduct"

theorem powerProduct_has_both_state_columns :
    g25PowerProductReq.assumes.isSome = true ∧ g25PowerProductReq.ensures.isSome = true :=
  ⟨rfl, rfl⟩

namespace Row

qparmspec_defs gDefsHere  from "FormalRV/Audit/Gidney2025/Gidney2025.prog"

end Row

#verify_clean powerProduct_has_both_state_columns

end FormalRV.Audit.Gidney2025.TransplantedLeafSpecs
