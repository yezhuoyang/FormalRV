import FormalRV.Examples.GE2021PreparationShared.EncoderExecution
import FormalRV.Examples.GE2021PreparationShared.EncoderServices
import FormalRV.QParamSpecSys.CallExecution.SavedPrimitiveRule

/-! One public caller rule for the encoder's already-checked implementation. -/
namespace FormalRV.Examples.GE2021PreparationShared.EncoderBoundary
open FormalRV.System.SysProg QParamSpecSys EncoderInput EncoderExecution
set_option autoImplicit false
set_option Elab.async false

theorem memory : CallMemoryRuleAssembly.Rule Input.timing env
    (CallMemory.events env (operations.map CallMemory.Action.primitive))
    PreparationLoopMemory.resident PreparationLoopMemory.resident 36800 1735720 1358 :=
  SavedPrimitiveRule.of_run memory_run (List.Perm.of_eq memory_boundary.2.1)
    (by intro lease member; exact of_decide_eq_true (List.all_eq_true.mp memory_boundary.2.2.1 lease member))
    memory_boundary.2.2.2 (by rw [memory_boundary.1]; decide) (by decide)
    (fun op member ↦ (EncoderServices.windows op member).1)

#verify_clean memory
end FormalRV.Examples.GE2021PreparationShared.EncoderBoundary
