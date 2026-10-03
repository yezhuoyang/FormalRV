import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25Trace
import FormalRV.QParamSpecSys.CallEventOrder

/-! Exact canonical memory-event order for the complete 5209-operation component. Adjacent
order evidence avoids evaluating a global sort; this is not a memory or service certificate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25EventOrder
open FormalRV.System.SysProg FormalRV.QParamSpecSys Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem exact : CallMemory.events program.env (Surface25Trace.ops.map CallMemory.Action.primitive) =
    Surface25Trace.ops.map CallMemory.Event.primitive := by
  apply CallEventOrder.primitive_canonical
  decide +kernel

#verify_clean exact
end FormalRV.Audit.SystemPaperInputs.Surface25EventOrder
