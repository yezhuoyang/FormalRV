import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.DefEnvCongr
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.Verifier.ProofGate

/-!
# Leaf source bindings and agreement with GE2021's definitions

This module binds the actual leaf source rows and checks the agreement of the `ppSpec` and `bit`
definitions with GE2021's source. It parses `g25PowerProductReq` from the Gidney2025 program
(`powerProduct_has_both_state_columns`), parses both define tables, and proves that they agree on
`ppNames` and that GE2021's are closed over them (`geDefs_gDefs_agree`, `ppDefinitions_closed`). Each
leaf row is proved from its own parsed source: the product row in `HoareLeafContracts`.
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

open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail

qparmspec_defs gDefsHere  from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
qparmspec_defs geDefsHere from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"

def ppNames : List String := ["ppSpec", "bit"]

theorem geDefs_gDefs_agree : DefAgreeOn geDefsHere gDefsHere ppNames := by
  intro nm hnm
  simp only [ppNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl
  · rfl
  · rfl

theorem ppDefinitions_closed : DefClosedOn geDefsHere ppNames := by
  intro nm hn d hd x hx
  simp only [ppNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  all_goals
    unfold geDefsHere at hd
    simp at hd
    subst d
    simp_all [SExpr.appsOf, ppNames]

#verify_clean geDefs_gDefs_agree
#verify_clean ppDefinitions_closed

end Row

#verify_clean powerProduct_has_both_state_columns

end FormalRV.Audit.Gidney2025.TransplantedLeafSpecs
