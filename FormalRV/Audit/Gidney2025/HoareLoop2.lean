import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.Audit.Gidney2025.Semantic.Loop2RowCorrect

/-!
# A Hoare invariant for Gidney2025's parsed reduction loop

The invariant records the exact accumulated measurement mixture. Future record slots start
clean and remain clean until their owning iteration. Each step uses the established measured
adder action, and `Triple.range` composes the iterations. The parsed call lowering is reused.
No universal extension of the old prepared-input specification is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.HoareLoop2

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisMxLCFold
open FormalRV.QParamSpec.BasisMeasChain
open FormalRV.QParamSpec.BasisRail (pureOf)
open FormalRV.Audit.Gidney2025.Loop2Row
open FormalRV.Audit.Gidney2025.ConstAdders
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets gDefs)
open FormalRV.QParamSpec.QParamSpec.Binding

qparmspec_def parsedLoopSpec from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  for "gLoop2"
prog_env parsedGadgets from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
qparmspec_defs parsedDefs from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

/-- A fresh source read agrees with the existing arithmetic proof's specification. -/
theorem parsed_spec_matches_existing_row : parsedLoopSpec = gL2Row := rfl

theorem parsed_gadgets_match_existing_environment : parsedGadgets = gGadgets := rfl

theorem parsed_definitions_match_existing_environment : parsedDefs = gDefs := rfl

/-- The circuit in `loop` is the call parsed from `70_Gidney2025.prog`. -/
theorem parsed_call (dim D cl modulus dlogBase cb F : Nat)
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 28) env
      (Circ.call "gLoop2"
        [.lit D, .lit cl, .lit modulus, .lit dlogBase, .lit cb] MapExpr.idM)).toBaseCom
      [] dim venv 0 =
        some (comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl)) :=
  gLoop2_lower dim D cl modulus dlogBase cb F hcl hclD env venv

/--
Compatibility with the proved parsed arithmetic endpoint. `PreparedAt` exposes the old row's
zero-initialized input domain; it does not assert that an arbitrary writer-supported state is
admissible. The state transformer here is the same parsed loop composed by `loop` above.
-/
theorem parsed_prepared_contract (F : Nat) (c : Ctx)
    (dim D cl modulus dlogBase cb : Nat)
    (hclC : c.lookupVar "cl" = (cl : ℂ))
    (hmdC : c.lookupVar "modulus" = (modulus : ℂ))
    (hdbC : c.lookupVar "dlogBase" = (dlogBase : ℂ))
    (hDC : c.lookupVar "D" = (D : ℂ))
    (hcl : 2 ≤ cl) (hclD : cl ≤ D) (hmd : modulus < 2 ^ cl)
    (hdim : cb + (D - cl) * (D + cl - 2) ≤ dim)
    (hsep : dlogBase + 3 * (D + 2) ≤ cb) :
    underBinders gDefs (2 * (D - cl) + F + 6) parsedLoopSpec.binders c
      (fun cc ↦ PreparedAt parsedLoopSpec gDefs (2 * (D - cl) + F + 6) cc dim
        (comAsc (l2Cell dim D cl modulus dlogBase cb) (D - cl))) := by
  rw [parsed_spec_matches_existing_row]
  exact preparedAt_of_specTriple gL2Row gDefs (2 * (D - cl) + F + 6) c dim _ rfl
    (FormalRV.Audit.Gidney2025.Loop2RowCorrect.gLoop2_correct F c dim D cl modulus
      dlogBase cb hclC hmdC hdbC hDC hcl hclD hmd hdim hsep)

end FormalRV.Audit.Gidney2025.HoareLoop2
