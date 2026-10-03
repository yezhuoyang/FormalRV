import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25Completion
import FormalRV.QParamSpecSys.OwnershipAssembly

/-! The exact primitive expansion of the optimized distance-25 component, stored as bounded
transparent data declarations. This is source linkage, not full service/memory admission or
quantum correctness of the upstream QEC compiler. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25Trace
open FormalRV.System.SysProg FormalRV.QParamSpecSys Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def expansion : {ops : List SysOp // Materialize.Expands program.gadgets program.witness
    [] [] 0 program.body ops} := by source_trace_by_parts timing

def ops : List SysOp := expansion.val

theorem source : Materialize.Expands program.gadgets program.witness [] [] 0
    program.body ops := expansion.property

#verify_clean expansion
#verify_clean source
end FormalRV.Audit.SystemPaperInputs.Surface25Trace
