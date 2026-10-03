import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25BorrowedData
import FormalRV.QParamSpecSys.BorrowedInputParts
import FormalRV.QParamSpecSys.LifetimePermutedInputs

/-! Bind the gadget's inferred first-use ports to the saved register-order memory execution.
Reverse accumulation is proved equal to canonical inference; no identities are assumed away. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25BorrowedInputs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalMemory Surface25BorrowedData
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000
set_option sys.borrowedAssembly.progressFile
  "compiler/_scratch/resource-review/surface25-borrowed-parts-stage.txt"

sys_keys inputs := BorrowedInputReverse.infer footprints
theorem inferred : inputs = BorrowedInputReverse.infer footprints := by borrowed_inputs_by_parts
#verify_clean inferred

theorem local_inputs : SourceServices.localInputs program.env bodyOps = inputs := by
  rw [BorrowedInputAssembly.local_inputs program.env bodyOps events]
  exact (BorrowedInputAssembly.infer_project program.env bodyOps).symm.trans
    ((congrArg BorrowedInputAssembly.infer footprints_exact).symm.trans
      ((BorrowedInputReverse.infer_eq footprints).symm.trans inferred.symm))
#verify_clean local_inputs

theorem input_permutation : inputs.Perm Surface25Memory.inputs := by decide +kernel
#verify_clean input_permutation

theorem ports : (SourceServices.localInputs program.env bodyOps).Perm Surface25Memory.inputs := by
  rw [local_inputs]
  exact input_permutation
#verify_clean ports

theorem count : inputs.length = 625 := by decide +kernel
#verify_clean count

def transported := LifetimePermutedInputs.transport executed ports
theorem exact_peak : transported.ledger.peak = 1133 :=
  (LifetimePermutedInputs.exact_peak executed ports).trans Surface25LocalMemory.exact_peak
#verify_clean exact_peak
end FormalRV.Audit.SystemPaperInputs.Surface25BorrowedInputs
