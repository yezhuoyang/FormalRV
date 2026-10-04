import FormalRV.QParamSpecSys.Materialize.ChronologicalIdentity

namespace FormalRV.QParamSpecSys.ChronologicalIdentityTests
open FormalRV.System.SysProg

private def env : String → Nat := fun _ ↦ 0
private def op (time qubit : Nat) : SysOp :=
  {kind := .gate1q 0, startAt := ⟨.lit time, .ns⟩, qubits := [Site.dataAt (.lit qubit)]}
private def raw := [op 0 0, op 0 1, op 5 0]
private def scheduled := ChronologicalIdentity.witness env raw (by decide +kernel)

theorem simultaneous_preserved : IndexedSchedule.select raw scheduled.order = raw :=
  ChronologicalIdentity.selected env raw _

theorem all_ids_once : scheduled.order.map Fin.val = [0, 1, 2] := by decide +kernel

theorem descending_rejected :
    decide (([op 0 0, op 5 0, op 4 1].map (fun gate ↦ gate.startAt.toNs env)).IsChain (· ≤ ·)) = false := by
  decide +kernel

#verify_clean simultaneous_preserved
#verify_clean all_ids_once
#verify_clean descending_rejected
end FormalRV.QParamSpecSys.ChronologicalIdentityTests
