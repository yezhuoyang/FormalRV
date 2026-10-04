import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds
import FormalRV.QParamSpecSys.CallMemory.CallMemoryAssembly
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory

/-! Three gates touch opposite sides of cached lease boundaries. The complete data register
remains owned: 65 qubits, with exactly 411 ns of mandatory work on one 137 ns gate slot. -/
namespace FormalRV.Examples.ScalableResourceBounds.WideLedger
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

sys_certify_service_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/wide_ledger.sysprog"

set_option sys.memoryAssembly.segmentEvents 1 in
def splitMemory : CallMemory.Certificate timing program.env
    (ops.map CallMemory.Action.primitive) (VerifiedResources.dataInputs 65) := by
  call_memory_by_parts

def reusedMemory : CallMemory.Certificate timing program.env
    (ops.map CallMemory.Action.primitive) (VerifiedResources.dataInputs 65) :=
  PrimitiveCallMemory.certificate (ops := ops) (by decide +kernel)
    lifetime_checked (VerifiedResources.dataInputs_unique 65)

theorem exact_ledger : splitMemory.final.outside = ledger ∧
    reusedMemory.final = splitMemory.final := by decide +kernel

theorem observed_upper : TextResourceAudit.ScheduledMatches certificate 65 411 := by decide +kernel
theorem declared_lower : lower_certificate.lower.qubits = 65 ∧
    lower_certificate.lower.runtimeNs = 411 := by decide +kernel

#verify_clean splitMemory
#verify_clean reusedMemory
#verify_clean exact_ledger
#verify_clean observed_upper
#verify_clean declared_lower
end FormalRV.Examples.ScalableResourceBounds.WideLedger
