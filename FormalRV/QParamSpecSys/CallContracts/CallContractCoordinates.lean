import FormalRV.QParamSpecSys.CallContracts.CallContractAssembly
import FormalRV.QParamSpecSys.Normalization.OperandNormalization

/-! Preserve concrete certificate data when only proven-equal time expressions or operand
representations change. This avoids unfolding a large local execution to inspect its peak
or memory summary. All run, borrowing, return and interval obligations remain canonical. -/
namespace FormalRV.QParamSpecSys.CallContractCoordinates
open FormalRV.System.SysProg
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
  {name : String} {start finish : Nat} {ops : List SysOp}

def interval (source : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (newStart newFinish : Nat) (sameStart : newStart = start) (sameFinish : newFinish = finish) :
    CallLifetimeContract.Certificate timing env fields name newStart newFinish ops :=
  {source with
    interval := by rw [sameStart, sameFinish]; exact source.interval
    runtimeBound := by rw [sameStart, sameFinish]; exact source.runtimeBound
    windows := by rw [sameStart, sameFinish]; exact source.windows
    returnReady := by rw [sameFinish]; exact source.returnReady}

def operands (source : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (actual : List SysOp) (normalized : actual.map (OperandNormalization.operation env) = ops) :
    CallLifetimeContract.Certificate timing env fields name start finish actual :=
  IdentityTransport.lifetimeContract OperandNormalization.identity env env
    (by rw [← normalized]; exact OperandNormalization.images env actual) source

theorem operands_ledger
    (source : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (actual : List SysOp) (normalized : actual.map (OperandNormalization.operation env) = ops) :
    (operands source actual normalized).ledger = source.ledger := OperandNormalization.memory _

theorem interval_ledger
    (source : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (newStart newFinish : Nat) (sameStart : newStart = start) (sameFinish : newFinish = finish) :
    (interval source newStart newFinish sameStart sameFinish).ledger = source.ledger := rfl

theorem primitive_peak
    (source : CallLifetimeContract.Certificate timing env fields name start finish ops) :
    (CallContractAssembly.LocalProof.ofStorage source).memory.final.peak = source.ledger.peak := rfl

theorem identity_peak (rho : IdentityTransport.Renaming) {targetEnv : String → Nat}
    {targets : List SysOp}
    (images : List.Forall₂ (IdentityTransport.OpImage rho env targetEnv) ops targets)
    (source : CallLifetimeContract.Certificate timing env fields name start finish ops) :
    (IdentityTransport.lifetimeContract rho env targetEnv images source).ledger.peak =
      source.ledger.peak := rfl

#verify_clean interval
#verify_clean operands
#verify_clean operands_ledger
#verify_clean interval_ledger
#verify_clean primitive_peak
#verify_clean identity_peak
end FormalRV.QParamSpecSys.CallContractCoordinates
