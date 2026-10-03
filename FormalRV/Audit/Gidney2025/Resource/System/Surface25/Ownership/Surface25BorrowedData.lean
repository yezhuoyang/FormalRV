import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25LocalMemory
import FormalRV.QParamSpecSys.BorrowedInputAssembly

/-! Compact qubit footprints from the exact saved extraction trace. Reflected lists are data;
both equations below are checked by Lean before any inference or preservation proof uses them. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25BorrowedData
open FormalRV.System.SysProg FormalRV.QParamSpecSys BorrowedInputAssembly
open Surface25Completion Surface25LocalMemory
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_footprints footprints := bodyOps.map (project program.env)
theorem footprints_exact : footprints = bodyOps.map (project program.env) := by rfl
#verify_clean footprints_exact

sys_keys released := bodyOps.flatMap (Lifetimes.releasedKeys program.env)
theorem released_exact : released = bodyOps.flatMap (Lifetimes.releasedKeys program.env) := by rfl
#verify_clean released_exact
end FormalRV.Audit.SystemPaperInputs.Surface25BorrowedData
