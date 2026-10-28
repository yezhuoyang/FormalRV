import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3
import FormalRV.Audit.Gidney2025.Resource.Logical.Loop3A2.HoareLoop3A2Cost

/-!
# Third-loop A2 repair: the body's cost against the source claims

This module binds the repaired body's cost directly to all five canonical source claims of the third-loop
step: it pins the source row and its `resource` shape (`definitions`, `source_row`, `resource_shape`),
defines the claimed vector `count` with `count_eq` and `count_parsed`, and proves `column`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Resource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisCostAlgebra (cost_add_eq)
open ResourceProof

qparmspec_defs defs from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
qparmspec_def row from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop3Step"

theorem definitions : defs = gDefs := rfl
theorem source_row : row = gL3StepReq := rfl
theorem resource_shape : row.resource = gL3StepReq.resource := rfl

def count (w e md tv : Nat) (tb : Nat → Nat) : Cost :=
  l3StepCoreCost w e tv md tb + { cliff := cxTableN (2 * w) (e + 2) tv tb }

theorem count_eq (w e md tv : Nat) (tb : Nat → Nat) :
    count w e md tv tb = l3StepCost w e tv md tb := by
  simp only [count, l3StepCoreCost, l3StepCost, cost_add_eq, Nat.add_zero]

theorem count_parsed (dim w e md tv : Nat) (tb : Nat → Nat) :
    specCostOK row defs 64 (gCtxL3S dim w (e + 1) md tv tb) (count w e md tv tb) := by
  rw [definitions, source_row, count_eq]
  exact gLoop3Step_R_count_parsed dim w e md tv tb

theorem column (G : Nat) (v : String → Nat) (e : Nat) (he : v "ell" = e + 1)
    (hw : 0 < v "w3") (tb : Nat → Nat) :
    SpecCost (HoareLoop3AdderReadout.callEnv v) [("Tanf", tb)]
      (FormalRV.QParam.elabAt HoareLoop3A2Calls.candidate [("Tanf", tb)] (G + 44)
        (HoareLoop3AdderReadout.callEnv v) HoareLoop3A2Lowering.body)
      row defs 64 (gCtxL3S (v "dim") (v "w3") (e + 1) (v "modulus") (v "tOff") tb) :=
  SpecCost.intro
    (HoareLoop3A2Cost.body_cost G v e he hw _ (HoareLoop3AdderReadout.callEnv v) tb rfl)
    (count_parsed (v "dim") (v "w3") e (v "modulus") (v "tOff") tb)

#verify_clean definitions
#verify_clean source_row
#verify_clean resource_shape
#verify_clean count_eq
#verify_clean count_parsed
#verify_clean column

end FormalRV.Audit.Gidney2025.HoareLoop3A2Resource
