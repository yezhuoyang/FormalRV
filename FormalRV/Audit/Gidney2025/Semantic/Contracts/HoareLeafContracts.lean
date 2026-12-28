import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductFamilyRows

/-!
# Coherent power-product contract and its parsed call

This module proves the coherent product clause of the parsed `powerProduct` row
`TransplantedLeafSpecs.g25PowerProductReq` and binds it to its actual parsed call.
`powerProduct_fields` reads the row's fields, `powerProduct_bounds` derives its layout bounds,
`powerProduct_block` proves the row as a `Block`, and `powerProduct_parsed_block` shows that the
parsed call lowers to a command at which the row holds.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLeafContracts

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily (family writer)

open TransplantedLeafSpecs (g25PowerProductReq)

theorem powerProduct_fields :
    g25PowerProductReq.binders = [("α", none)] ∧
    g25PowerProductReq.assumes = some { ket := family "dim" (writer "dim" false) } ∧
    g25PowerProductReq.ensures = some { ket := family "dim" (writer "dim" true) } := by
  exact ⟨rfl, rfl, rfl⟩

theorem powerProduct_bounds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefsHere (F + 2) c g25PowerProductReq.requires) :
    0 < v "k" ∧ v "addrBase" + v "k" ≤ v "ppBase" ∧
      v "ppBase" + 2 ^ v "k" ≤ v "dim" := by
  change _ ∧ _ ∧ _ at hr
  have va (n : String) := valN_var gDefsHere (F + 2) c n (v n) (hv n)
  exact ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (va _) hr.1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _) (va _)) (va _) hr.2.1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _)
      (valN_pow _ _ _ _ _ 2 (v "k") (evalF_lit_any _ _ _ _) (va _))) (va _) hr.2.2⟩

theorem powerProduct_block (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    Block g25PowerProductReq gDefsHere (F + 2) c (v "dim")
      (GidneyEkera2021.HoarePowerProductCoh.command
        (v "dim") (v "addrBase") (v "ppBase") (v "k")) := by
  unfold Block
  rw [powerProduct_fields.1]
  intro α hr
  let cc : Ctx := { c with amps := ("α", α) :: c.amps }
  obtain ⟨hk, hsep, hfit⟩ := powerProduct_bounds F cc v hv hr
  exact HoareProductFamilyRows.compute_blockAt g25PowerProductReq F cc v hv hk hsep hfit
    powerProduct_fields.2.1 powerProduct_fields.2.2

theorem powerProduct_parsed_block (F fuel : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (aenv : ArrEnv) (env venv : VarEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt ResourceProof.gGadgets aenv (fuel + 7) env (.call "powerProduct"
        [.lit (v "k"), .lit (v "addrBase"), .lit (v "ppBase")] .idM)).toBaseCom
          aenv (v "dim") venv 0 = some C ∧
      Block g25PowerProductReq gDefsHere (F + 2) c (v "dim") C := by
  refine ⟨_, ?_, powerProduct_block F c v hv⟩
  exact GidneyEkera2021.SemanticProof.pp_lower (G := ResourceProof.gGadgets) (v "dim")
    (v "addrBase") (v "ppBase") (v "k") fuel (.var "k") (.var "addrBase") (.var "ppBase") aenv
    [("k", v "k"), ("addrBase", v "addrBase"), ("ppBase", v "ppBase")] rfl rfl rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) venv

#verify_clean powerProduct_fields
#verify_clean powerProduct_bounds
#verify_clean powerProduct_block
#verify_clean powerProduct_parsed_block

end FormalRV.Audit.Gidney2025.HoareLeafContracts
