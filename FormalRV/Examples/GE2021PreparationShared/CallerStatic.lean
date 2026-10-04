import FormalRV.Examples.GE2021PreparationShared.EncoderInput
import FormalRV.QParamSpecSys.Certificate.OperationListChecks

/-! Cache the literal caller prefix separately from symbolic loop assembly. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerStatic
open FormalRV.System.SysProg QParamSpecSys EncoderInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

def totals : Totals := ⟨.lit 0, .lit 20385, .lit 0, .lit 19656⟩
def check (environment : String → Nat) (op : SysOp) : Bool :=
  VerifiedResources.supported environment op &&
  VerifiedResources.factoryFits Input.timing environment [] op &&
  VerifiedResources.withinDeclarations environment totals op &&
  MachineContract.timed Input.timing environment op

theorem encoder : operations.all (check env) = true := by
  sys_check_operations

#verify_clean encoder
end FormalRV.Examples.GE2021PreparationShared.CallerStatic
