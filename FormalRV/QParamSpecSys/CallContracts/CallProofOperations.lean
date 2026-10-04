import FormalRV.QParamSpecSys.SourceAssembly.SourceServices

/-! Change only a local proof's operation-list index along a proved equality. The public
memory summary is unchanged. This avoids reducing thousands of primitive groups when a
source-layout projection and its saved implementation use different list expressions. -/
namespace FormalRV.QParamSpecSys.CallProofOperations
open FormalRV.System.SysProg
set_option autoImplicit false

def transport {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}
    (proof : CallContractAssembly.LocalProof timing env fields name start finish ops actions)
    (target : List SysOp) (same : target = ops) :
    CallContractAssembly.LocalProof timing env fields name start finish target actions :=
  same.symm ▸ proof

theorem summary {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}
    (proof : CallContractAssembly.LocalProof timing env fields name start finish ops actions)
    (target : List SysOp) (same : target = ops) :
    SourceServices.memorySummary (transport proof target same).storage (transport proof target same).memory =
      SourceServices.memorySummary proof.storage proof.memory := by
  cases same
  rfl

#verify_clean transport
#verify_clean summary
end FormalRV.QParamSpecSys.CallProofOperations
