import FormalRV.QParamSpecSys.CallMemory.CallLifetimeContract

/-! Reuse an implementation under a larger authored budget. The implementation,
borrowed identities, actual peak, interval, and private returns are unchanged. -/
namespace FormalRV.QParamSpecSys.CallContractBudget
open FormalRV.System.SysProg
set_option autoImplicit false

def widen {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    (saved : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (actualFields : List (String × Nat)) (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget actualFields (name ++ "_") = some budget)
    (returned : CallLifetimeContract.returnCount actualFields name = some saved.returned)
    (space : saved.budget.qubits ≤ budget.qubits)
    (time : saved.budget.runtimeNs ≤ budget.runtimeNs) :
    CallLifetimeContract.Certificate timing env actualFields name start finish ops :=
  {saved with
    budget := budget
    named := named
    namedReturn := returned
    peakBound := saved.peakBound.trans space
    runtimeBound := saved.runtimeBound.trans time}

theorem widen_ledger {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    (saved : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (actualFields : List (String × Nat)) (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget actualFields (name ++ "_") = some budget)
    (returned : CallLifetimeContract.returnCount actualFields name = some saved.returned)
    (space : saved.budget.qubits ≤ budget.qubits)
    (time : saved.budget.runtimeNs ≤ budget.runtimeNs) :
    (widen saved actualFields budget named returned space time).ledger = saved.ledger := rfl

#verify_clean widen
#verify_clean widen_ledger
end FormalRV.QParamSpecSys.CallContractBudget
