import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.QParamSpec.Hoare.PairRange
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh

/-!
# The parsed `powerProduct` call is the coherent command

This module shows that the coherent power-product command `command` of
`SharedGadgets/Semantic/Arithmetic/PhaseProducts/HoarePowerProductCoh` is the lowering of the parsed
`powerProduct` call of `GE2021.prog`, with the caller's array environment and an independent
lowering environment (`parsed_call_elab`, `parsed_call_lower`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.Arithmetic
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof FormalRV.Audit.SharedGadgets.SemanticProof

theorem parsed_call_elab (k ab pp fuel : Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt geGadgets aenv (fuel + 7) env
      (Circ.call "powerProduct" [.lit k, .lit ab, .lit pp] MapExpr.idM) =
    elabAt geGadgets aenv (fuel + 6) [("k", k), ("addrBase", ab), ("ppBase", pp)]
      ppLoop := rfl

/-- The coherent command above is the lowering of the actual parsed gadget call, with the
caller's array environment and independent lowering environment retained. -/
theorem parsed_call_lower (dim k ab pp fuel : Nat) (aenv : ArrEnv) (env venv : VarEnv) :
    (elabAt geGadgets aenv (fuel + 7) env
      (Circ.call "powerProduct" [.lit k, .lit ab, .lit pp] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some (SharedGadgets.HoarePowerProductCoh.command dim ab pp k) := by
  rw [parsed_call_elab]
  exact pp_lower dim ab pp k fuel (.var "k") (.var "addrBase") (.var "ppBase") aenv
    [("k", k), ("addrBase", ab), ("ppBase", pp)] rfl rfl rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) venv

#verify_clean parsed_call_elab

end FormalRV.Audit.GidneyEkera2021.HoarePowerProductCoh
