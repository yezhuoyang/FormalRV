import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25BorrowedData
import FormalRV.QParamSpecSys.PermutedPrimitiveStorage

/-! Named storage obligations for the actual extraction gadget, using its saved execution.
These facts retain the printed gadget deadline and budget; input-order binding is separate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25StorageFacts
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalMemory
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def budget : AuthoredResourceSpec.Budget := ⟨1352, 202175⟩
#eval IO.FS.writeFile
  "compiler/_scratch/resource-review/surface25-storage-stage.txt" "named budget"

theorem named : AuthoredResourceSpec.readBudget fields "surfaceRound_" = some budget := by
  rfl
#verify_clean named
#eval IO.FS.writeFile
  "compiler/_scratch/resource-review/surface25-storage-stage.txt" "named return"

theorem named_return : CallLifetimeContract.returnCount fields "surfaceRound" = some 0 := by
  rfl
#verify_clean named_return
#eval IO.FS.writeFile
  "compiler/_scratch/resource-review/surface25-storage-stage.txt" "windows"

theorem windows : bodyOps.all (fun op ↦ decide (0 ≤ op.startAt.toNs program.env ∧
    op.startAt.toNs program.env + opHoldNsAt timing program.env op.kind ≤ 202175)) = true := by
  rfl
#verify_clean windows
#eval IO.FS.writeFile
  "compiler/_scratch/resource-review/surface25-storage-stage.txt" "readiness"

theorem ready : ledger.live.all (fun lease ↦ decide (lease.busyUntil ≤ 202175)) = true := by
  rfl
#verify_clean ready
#eval IO.FS.writeFile
  "compiler/_scratch/resource-review/surface25-storage-stage.txt" "private returns"

theorem private_returns : CallLifetimeContract.retained Surface25Memory.inputs ledger = [] := by
  exact PermutedPrimitiveStorage.no_private_of_keys Surface25LocalMemory.exact_returns
#verify_clean private_returns
#eval IO.FS.writeFile
  "compiler/_scratch/resource-review/surface25-storage-stage.txt" "input preservation"

theorem preserved : CallLifetimeContract.preservesInputs program.env Surface25Memory.inputs
    bodyOps ledger = true := by
  apply PermutedPrimitiveStorage.preserves_of_keys (keys := Surface25LocalMemory.exact_returns)
  rw [← Surface25BorrowedData.released_exact]
  apply PermutedPrimitiveStorage.data_not_released
  decide +kernel

#verify_clean preserved
end FormalRV.Audit.SystemPaperInputs.Surface25StorageFacts
