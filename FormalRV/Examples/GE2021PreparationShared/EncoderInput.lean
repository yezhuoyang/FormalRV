import FormalRV.Examples.GE2021PreparationShared.Input
import FormalRV.QParamSpecSys.Materialize.PrimitiveSourcePrefix
import FormalRV.QParamSpecSys.Materialize.PrimitiveSourceList

/-! The actual encoder prefix, extracted without expanding the preparation or
maintenance loops. Each cached instruction is checked against the parsed source. -/
namespace FormalRV.Examples.GE2021PreparationShared.EncoderInput
open FormalRV.System.SysProg QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

def allocation := match Input.program.body with | .seq first _ => first | _ => .skip
def rest := match Input.program.body with | .seq _ remaining => remaining | _ => .skip
sys_trace operations := some (PrimitiveSourcePrefix.split rest).1
def tail := (PrimitiveSourcePrefix.split rest).2

theorem cached : (PrimitiveSourcePrefix.split rest).1 = operations := by rfl
theorem count : operations.length = 2498 := by decide +kernel
theorem exact_source : Input.program.body =
    .seq allocation (PrimitiveSourcePrefix.attach operations tail) := by
  rw [← cached, tail, PrimitiveSourcePrefix.reconstruct]
  rfl

def env := envOf []
theorem normalized : operations.all (PrimitiveSourceList.normalized []) = true := by decide +kernel
theorem no_allocations : operations.all (fun op ↦
    decide (Lifetimes.allocationKeys env op = [] ∧ Lifetimes.releasedKeys env op = [] ∧
      Lifetimes.workspaceKeys env op = [])) = true := by decide +kernel

#verify_clean cached
#verify_clean count
#verify_clean exact_source
#verify_clean normalized
#verify_clean no_allocations
end FormalRV.Examples.GE2021PreparationShared.EncoderInput
