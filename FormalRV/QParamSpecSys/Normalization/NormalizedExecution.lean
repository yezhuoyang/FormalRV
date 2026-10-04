import FormalRV.QParamSpecSys.Normalization.PayloadNormalization

/-! Transfer a saved execution back to closed source arithmetic while retaining the exact
boundary states. Register addresses and opcode payloads use the existing normalization rules. -/
namespace FormalRV.QParamSpecSys.NormalizedExecution
open FormalRV.System.SysProg
set_option autoImplicit false

def operations (env : String → Nat) (ops : List SysOp) :=
  (ops.map (OperandNormalization.operation env)).map (PayloadNormalization.operation env)

theorem memory_run (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Lifetimes.Ledger) :
    Lifetimes.run timing env (operations env ops) before = Lifetimes.run timing env ops before := by
  rw [operations, PayloadNormalization.memory_run]
  have image := IdentityTransport.memory_run OperandNormalization.identity timing
    (OperandNormalization.images env ops) before
  have identity : IdentityTransport.memory OperandNormalization.identity = id :=
    funext OperandNormalization.memory
  simpa only [identity, id_eq, Option.map_id] using image.symm

theorem protocol_run (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before : Protocol.State) :
    Protocol.run timing env (operations env ops) before = Protocol.run timing env ops before := by
  rw [operations, PayloadNormalization.protocol_run]
  have image := IdentityTransport.protocol_run OperandNormalization.identity timing
    (OperandNormalization.images env ops) before
  have identity : IdentityTransport.protocol OperandNormalization.identity = id :=
    funext OperandNormalization.protocol
  simpa only [identity, id_eq, Option.map_id] using image.symm

/-- No caller history, return state, allocation or historical peak is changed by this bridge. -/
def execution {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before : Lifetimes.Ledger} {ports : Protocol.State} {bound : Nat}
    (saved : ExecutionComposition.Certificate timing env (operations env ops) before ports bound) :
    ExecutionComposition.Certificate timing env ops before ports bound where
  memoryAfter := saved.memoryAfter
  protocolAfter := saved.protocolAfter
  lifetime := (memory_run timing env ops before).symm.trans saved.lifetime
  protocol := (protocol_run timing env ops ports).symm.trans saved.protocol
  peakBound := saved.peakBound

/-- Reuse a local execution family after proving the caller's coordinates match it. -/
def of_equal {timing : SysParams} {env : String → Nat} {source target : List SysOp}
    {before : Lifetimes.Ledger} {ports : Protocol.State} {bound : Nat}
    (coordinates : operations env source = target)
    (saved : ExecutionComposition.Certificate timing env target before ports bound) :
    ExecutionComposition.Certificate timing env source before ports bound where
  memoryAfter := saved.memoryAfter
  protocolAfter := saved.protocolAfter
  lifetime := by rw [← memory_run, coordinates]; exact saved.lifetime
  protocol := by rw [← protocol_run, coordinates]; exact saved.protocol
  peakBound := saved.peakBound

theorem memory_after {timing : SysParams} {env : String → Nat} {source target : List SysOp}
    {before : Lifetimes.Ledger} {ports : Protocol.State} {bound : Nat}
    (coordinates : operations env source = target)
    (saved : ExecutionComposition.Certificate timing env target before ports bound) :
    (of_equal coordinates saved).memoryAfter = saved.memoryAfter := rfl

theorem protocol_after {timing : SysParams} {env : String → Nat} {source target : List SysOp}
    {before : Lifetimes.Ledger} {ports : Protocol.State} {bound : Nat}
    (coordinates : operations env source = target)
    (saved : ExecutionComposition.Certificate timing env target before ports bound) :
    (of_equal coordinates saved).protocolAfter = saved.protocolAfter := rfl

attribute [irreducible] of_equal

#verify_clean memory_run
#verify_clean protocol_run
#verify_clean execution
#verify_clean of_equal
#verify_clean memory_after
#verify_clean protocol_after
end FormalRV.QParamSpecSys.NormalizedExecution
