import FormalRV.Examples.GE2021Preparation.Input

/-! Candidate trace data for the complete preparation. Exporting data separately lets the
proof process start without retaining the quotation/compiler heap. This module proves no
source expansion or resource admission; Trace.lean must check the original source equation. -/
namespace FormalRV.Examples.GE2021Preparation.TraceData
open FormalRV.System.SysProg FormalRV.QParamSpecSys Input
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false

-- Search fuel is not a premise of resource validity.
def fuel : Nat := 400000
#eval IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-trace-data-stage.txt"
  "materializing"
sys_trace ops := Materialize.materialize fuel program.witness program.gadgets program.body
#eval IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-trace-data-stage.txt"
  "candidate quoted"

end FormalRV.Examples.GE2021Preparation.TraceData
