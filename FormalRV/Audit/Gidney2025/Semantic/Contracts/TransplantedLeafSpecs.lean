import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.BlockFieldCongr
import FormalRV.QParamSpec.DefEnvCongr
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.Verifier.ProofGate

/-!
Actual leaf source bindings, and the agreement of the `ppSpec`/`bit` definitions with GE2021's
source. Each leaf row is proved from its own parsed source: the product row in
`HoareLeafContracts`, the full-state masked-phase row in `HoareMaskedPhaseConsume`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.TransplantedLeafSpecs

open FormalRV.QParamSpec.QParamSpec

qparmspec_def g25PowerProductReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "powerProduct"
qparmspec_def g25MaskedPhaseFlipsReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "maskedPhaseFlips"

theorem powerProduct_has_both_state_columns :
    g25PowerProductReq.assumes.isSome = true ∧ g25PowerProductReq.ensures.isSome = true :=
  ⟨rfl, rfl⟩

theorem maskedPhaseFlips_has_both_state_columns :
    g25MaskedPhaseFlipsReq.assumes.isSome = true ∧ g25MaskedPhaseFlipsReq.ensures.isSome = true :=
  ⟨rfl, rfl⟩

theorem maskedPhaseFlips_width_covers_both_tables :
    g25MaskedPhaseFlipsReq.qWidth
      = some (SExpr.max ((SExpr.var "ppLow").add ((SExpr.lit 2).pow (SExpr.var "kL")))
                        ((SExpr.var "ppHigh").add ((SExpr.lit 2).pow (SExpr.var "kH")))) := rfl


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
#verify_clean maskedPhaseFlips_has_both_state_columns
#verify_clean maskedPhaseFlips_width_covers_both_tables

end FormalRV.Audit.Gidney2025.TransplantedLeafSpecs
