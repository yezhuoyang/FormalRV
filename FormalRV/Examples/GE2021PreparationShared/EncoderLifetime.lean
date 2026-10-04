import FormalRV.Examples.GE2021PreparationShared.EncoderInput
import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionAssembly

/-! The encoder's one-time local lifetime check, saved independently of its caller. -/
namespace FormalRV.Examples.GE2021PreparationShared.EncoderLifetime
open FormalRV.System.SysProg QParamSpecSys Lifetimes EncoderInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.lifetimeSelection.progressFile "compiler/_scratch/resource-review/encoder-selection-progress.txt"

def inputs : List Key := (List.range 729).map (fun i ↦ (.anc, i))
sys_ledger finalMemory := run Input.timing env operations (initial inputs)
theorem selected : LifetimeSelection.Derivation Input.timing env operations
    (initial inputs) finalMemory := by lifetime_by_selection

#verify_clean selected
end FormalRV.Examples.GE2021PreparationShared.EncoderLifetime
