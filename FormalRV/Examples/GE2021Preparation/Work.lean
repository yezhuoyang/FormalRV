import FormalRV.Examples.GE2021Preparation.Trace
import FormalRV.QParamSpecSys.LowerBounds.OperationListFold
import FormalRV.Examples.GE2021Preparation.WorkCandidates

/-! Exact canonical service work of the entire emitted preparation, with bounded kernel
calculations. Every instruction occurrence contributes, independently of its start time. -/
namespace FormalRV.Examples.GE2021Preparation.Work
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData OperationListFold
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false
set_option sys.operationFold.progressFile "compiler/_scratch/resource-review/ge2021-work-stage.txt"

def serviceWork : MachineContract.Axis → Nat
  | .gates => 6558320
  | .factories => 0
  | .decoders => 108000
  | .classical => 47174400
  | .routing => 116922000
  | .ancilla => 24316400

theorem exact_work (axis : MachineContract.Axis) :
    ProgramResourceBounds.work timing program.env [] axis ops = serviceWork axis := by
  cases axis with
  | gates =>
    sys_fold_operations using workRule timing program.env [] .gates candidates WorkCandidates.gates
  | factories =>
    sys_fold_operations using workRule timing program.env [] .factories
      candidates WorkCandidates.factories
  | decoders =>
    sys_fold_operations using workRule timing program.env [] .decoders
      candidates WorkCandidates.decoders
  | classical =>
    sys_fold_operations using workRule timing program.env [] .classical
      candidates WorkCandidates.classical
  | routing =>
    sys_fold_operations using workRule timing program.env [] .routing
      candidates WorkCandidates.routing
  | ancilla =>
    sys_fold_operations using workRule timing program.env [] .ancilla
      candidates WorkCandidates.ancilla

#verify_clean exact_work
end FormalRV.Examples.GE2021Preparation.Work
