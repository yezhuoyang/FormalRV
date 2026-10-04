import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Sixty-four opaque calls exercise more than one loop proof piece. At this
machine's 137 ns gate duration and one gate slot, mandatory gate work gives the
same 8,768 ns lower bound as the admitted upper schedule. -/
namespace FormalRV.Examples.ScalableResourceBounds.LoopChunks
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_service_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/loop_chunks.sysprog"

theorem observed_upper : TextResourceAudit.ScheduledMatches certificate 1 8768 := by decide +kernel
theorem declared_lower : lower_certificate.lower.qubits = 1 ∧
    lower_certificate.lower.runtimeNs = 8768 := by decide +kernel

#verify_clean observed_upper
#verify_clean declared_lower
end FormalRV.Examples.ScalableResourceBounds.LoopChunks
