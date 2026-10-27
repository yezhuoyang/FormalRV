import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareLeafContracts
import FormalRV.QParamSpec.Hoare.DefinitionTransport

/-!
# Gidney 2025 parsed power-product call and its row

This module proves `parsed_block`: Gidney 2025's parsed `powerProduct` call lowers to a command that meets
the parsed row `g25PowerProductReq`, from the leaf contract `HoareLeafContracts.powerProduct_parsed_block`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open Gidney2025.TransplantedLeafSpecs Gidney2025.TransplantedLeafSpecs.Row

namespace Gidney2025.HoarePowerProductContract

theorem parsed_block (F fuel : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (aenv : ArrEnv) (env venv : VarEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt ResourceProof.gGadgets aenv (fuel + 7) env (.call "powerProduct"
        [.lit (v "k"), .lit (v "addrBase"), .lit (v "ppBase")] .idM)).toBaseCom
          aenv (v "dim") venv 0 = some C ∧
      Block g25PowerProductReq gDefsHere (F + 2) c (v "dim") C :=
  HoareLeafContracts.powerProduct_parsed_block F fuel c v hv aenv env venv

#verify_clean parsed_block

end Gidney2025.HoarePowerProductContract

end FormalRV.Audit
