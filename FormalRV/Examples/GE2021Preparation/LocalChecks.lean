import FormalRV.Examples.GE2021Preparation.LinkedInput
import FormalRV.QParamSpecSys.Certificate.OperationListChecks

/-! Export the bounded local source checks independently of subsequent file-level proofs. -/
namespace FormalRV.Examples.GE2021Preparation.LocalChecks
open FormalRV.QParamSpecSys LinkedInput TraceData
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option sys.operationChecks.progressFile
  "compiler/_scratch/resource-review/ge2021-local-stage.txt"

theorem normalized : ops.all (PrimitiveSourceList.normalized program.witness) = true :=
  by sys_check_operations

#eval IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-local-stage.txt" "axiom audit"
#verify_clean normalized
end FormalRV.Examples.GE2021Preparation.LocalChecks
