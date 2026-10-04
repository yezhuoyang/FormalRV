import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch

/-! Package the canonical sequential constructor behind a proved return boundary.
Clients retain readiness and exact record identities without reducing callee implementations. -/
namespace FormalRV.QParamSpecSys.ReadyExecutionComposition
open FormalRV.System.SysProg Lifetimes ClosedExecutionEpoch
set_option autoImplicit false

theorem sequential {timing : SysParams} {env : String → Nat} {firstOps secondOps : List SysOp}
    {memory : Ledger} {protocol : Protocol.State} {bound finish : Nat} {outputs : List Key}
    (first : ExecutionComposition.Certificate timing env firstOps memory protocol bound)
    (second : ExecutionComposition.Certificate timing env secondOps
      first.memoryAfter first.protocolAfter bound)
    (ready : ReadyBoundary outputs finish bound second.memoryAfter second.protocolAfter) :
    ∃ result : ExecutionComposition.Certificate timing env (firstOps ++ secondOps)
        memory protocol bound,
      ReadyBoundary outputs finish bound result.memoryAfter result.protocolAfter ∧
        result.protocolAfter.records = second.protocolAfter.records :=
  ⟨ExecutionComposition.sequential first second, ready, rfl⟩

#verify_clean sequential
end FormalRV.QParamSpecSys.ReadyExecutionComposition
