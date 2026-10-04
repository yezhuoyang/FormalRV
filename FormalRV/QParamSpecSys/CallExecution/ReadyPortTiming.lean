import FormalRV.QParamSpecSys.CallExecution.ReadyPortExecution

/-! A later ready boundary preserves the exact ledger, records and historical peak.
This consequence rule accounts for reserved empty slots without inventing operations. -/
namespace FormalRV.QParamSpecSys.ReadyPortExecution
open FormalRV.System.SysProg
set_option autoImplicit false

theorem Boundary.later {ports : List Lifetimes.Key} {start finish bound : Nat}
    {memory : Lifetimes.Ledger} {history : Protocol.State}
    (before : Boundary ports start bound memory history) (later : start ≤ finish) :
    Boundary ports finish bound memory history :=
  ⟨⟨before.ready.keys, fun lease member ↦ (before.ready.ready lease member).trans later,
    before.ready.memoryClock.trans later, before.ready.sane, before.ready.peak,
    before.ready.protocolClock.trans later⟩, before.ports⟩

#verify_clean Boundary.later
end FormalRV.QParamSpecSys.ReadyPortExecution
