import FormalRV.Examples.GE2021PreparationShared.Images
import FormalRV.QParamSpecSys.Certificate.OperationListChecks

/-! Static admission of the actual helper remains separate from execution transport.
This checks physical registers, opcode arities and explicit release syntax; legacy implicit
consumption fields cannot be hidden by a resource-identity mapping. -/
namespace FormalRV.Examples.GE2021PreparationShared.AncillaAdmission
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem supported : Input.operations.all (VerifiedResources.supported Images.env) = true := by
  sys_check_operations

theorem factories : Input.operations.all
    (VerifiedResources.factoryFits Input.timing Images.env []) = true := by
  sys_check_operations

#verify_clean supported
#verify_clean factories
end FormalRV.Examples.GE2021PreparationShared.AncillaAdmission
