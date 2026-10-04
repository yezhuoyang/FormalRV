import FormalRV.QParamSpecSys.CallMemory.BorrowedExecution

/-! A hand-sized mixed allocation/use/release contract. Unused incoming data is deliberately
excluded from the exact borrowed set: successful execution alone cannot prove input coverage. -/
namespace FormalRV.QParamSpecSys.BorrowedExecution.Tests
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

private def timing : SysParams := ⟨7, 17, 23, 11, 31, 43, 59, 2⟩
private def env : String → Nat := fun _ ↦ 0
private def ops : List SysOp :=
  [{ kind := .requestAncilla (.lit 2), qubits := [Site.ancAt (.lit 4)], startAt := ⟨.lit 0, .ns⟩ },
   { kind := .gate1q 0, qubits := [Site.ancAt (.lit 4)], startAt := ⟨.lit 11, .ns⟩ },
   { kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 11, .ns⟩ },
   { kind := .releaseAncilla (.lit 2), qubits := [Site.ancAt (.lit 4)],
     startAt := ⟨.lit 18, .ns⟩ }]

private def after : Ledger := ⟨[⟨(.data, 0), 18⟩], 3, 18⟩

theorem executed : run timing env ops (initial [(.data, 0)]) = some after := by decide +kernel

theorem exact_ports : (CallLifetimeContract.borrowed env ops).Perm [(.data, 0)] := by
  apply ports_of_run executed (by decide)
  intro key member
  have same : key = (Reg.data, 0) := List.mem_singleton.mp member
  subst key
  decide +kernel

theorem unused_inputs_need_coverage :
    (run timing env ops (initial [(.data, 0), (.data, 1)])).isSome = true ∧
      (Reg.data, 1) ∉ ops.flatMap (fun op ↦ usedKeys env op ++ releasedKeys env op) ∧
      ¬(CallLifetimeContract.borrowed env ops).Perm [(.data, 0), (.data, 1)] := by
  decide +kernel

#verify_clean executed
#verify_clean exact_ports
#verify_clean unused_inputs_need_coverage
end FormalRV.QParamSpecSys.BorrowedExecution.Tests
