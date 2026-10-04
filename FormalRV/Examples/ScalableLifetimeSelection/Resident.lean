import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionAssembly
import FormalRV.Examples.ScalableLifetimeSelection.ResidentInput

/-! Each bounded local proof keeps the 100 resident qubits charged without replaying their leases.
The final bulk return uses the existing canonical whole-allocation release rule.
-/
namespace FormalRV.Examples.ScalableLifetimeSelection.Resident
open FormalRV.QParamSpecSys Lifetimes LifetimeSelection
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option sys.lifetimeSelection.blockSize 16
set_option sys.lifetimeSelection.progressFile
  "compiler/_scratch/resource-review/LifetimeSelectionResident-progress.log"

theorem selected : Derivation ResidentInput.timing ResidentInput.program.env ResidentInput.ops
    (initial []) ResidentInput.ledger := by lifetime_by_selection

theorem canonical : run ResidentInput.timing ResidentInput.program.env ResidentInput.ops
    (initial []) = some ResidentInput.ledger := closed_run selected (by decide +kernel)

#verify_clean selected
#verify_clean canonical
end FormalRV.Examples.ScalableLifetimeSelection.Resident
