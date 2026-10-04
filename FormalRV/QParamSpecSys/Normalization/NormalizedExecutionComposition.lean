import FormalRV.QParamSpecSys.Normalization.NormalizedExecution

/-! Replace one composed source fragment by its normalized saved implementation without
normalizing or inspecting the preceding fragment again. Return states are unchanged. -/
namespace FormalRV.QParamSpecSys.NormalizedExecution
open FormalRV.System.SysProg
set_option autoImplicit false

def of_suffix_equal {timing : SysParams} {env : String → Nat}
    {first source target : List SysOp} {memory : Lifetimes.Ledger} {ports : Protocol.State}
    {bound : Nat} (coordinates : operations env source = target)
    (saved : ExecutionComposition.Certificate timing env (first ++ target) memory ports bound) :
    ExecutionComposition.Certificate timing env (first ++ source) memory ports bound where
  memoryAfter := saved.memoryAfter
  protocolAfter := saved.protocolAfter
  lifetime := by
    have same : Lifetimes.run timing env source = Lifetimes.run timing env target := by
      funext initial
      rw [← memory_run, coordinates]
    rw [Lifetimes.run_append, same, ← Lifetimes.run_append]
    exact saved.lifetime
  protocol := by
    have same : Protocol.run timing env source = Protocol.run timing env target := by
      funext initial
      rw [← protocol_run, coordinates]
    rw [Protocol.run_append, same, ← Protocol.run_append]
    exact saved.protocol
  peakBound := saved.peakBound

#verify_clean of_suffix_equal
end FormalRV.QParamSpecSys.NormalizedExecution
