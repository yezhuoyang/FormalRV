import FormalRV.QParamSpecSys.CallContracts.CallContractCoordinates

/-! Reindex a saved local proof by explicitly equal call times. Only proof fields change;
the implementation ledger and opaque memory certificate are retained by reference. -/
namespace FormalRV.QParamSpecSys.LocalProofInterval
open FormalRV.System.SysProg
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
  {name : String} {start finish : Nat} {ops : List SysOp} {actions : List CallMemory.Action}

def transport (saved : CallContractAssembly.LocalProof timing env fields name
    start finish ops actions) (newStart newFinish : Nat)
    (sameStart : newStart = start) (sameFinish : newFinish = finish) :
    CallContractAssembly.LocalProof timing env fields name newStart newFinish ops actions where
  storage := CallContractCoordinates.interval saved.storage newStart newFinish sameStart sameFinish
  memory := saved.memory
  memoryBound := saved.memoryBound
  physicalBound := saved.physicalBound
  returns := saved.returns

theorem summary (saved : CallContractAssembly.LocalProof timing env fields name
    start finish ops actions) (newStart newFinish : Nat)
    (sameStart : newStart = start) (sameFinish : newFinish = finish) :
    SourceServices.memorySummary (transport saved newStart newFinish sameStart sameFinish).storage
      (transport saved newStart newFinish sameStart sameFinish).memory =
      SourceServices.memorySummary saved.storage saved.memory := by
  simp only [transport, SourceServices.memorySummary, CallContractCoordinates.interval,
    sameStart, sameFinish]

#verify_clean transport
#verify_clean summary
end FormalRV.QParamSpecSys.LocalProofInterval
