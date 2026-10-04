import FormalRV.Examples.GadgetServices.MachineBatchFamily
import FormalRV.QParamSpecSys.CallMemory.BorrowedInference

/-! Borrowed identities and returned leases for arbitrary batch lengths and machine timings.
The empty batch borrows nothing; every nonempty batch borrows only the caller's data qubit.
These summaries describe the chronological body and do not themselves certify a named call.
-/
namespace FormalRV.Examples.GadgetServices.BatchBorrowedFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open MachineBatchFamily BorrowedInference
set_option autoImplicit false

theorem local_summary (c : Context) (env : String → Nat) (abase epoch i : Nat) :
    infer env (body c abase epoch i) = ([ (.anc, abase + i) ], [ (.data, 0) ]) := by
  simp [infer, scan, join, leaf, body, BatchMemoryFamily.operation,
    SingleGateCall.operation, LifetimeFrame.opened, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.usedKeys, Lifetimes.releasedKeys,
    Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, nexpr_eval, List.filter]

theorem summary (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    infer env (trace c abase epoch n) =
      ((List.range n).map (fun i ↦ (Reg.anc, abase + i)), List.replicate n (Reg.data, 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [trace, List.range_succ, List.flatMap_append]
      change infer env (trace c abase epoch n ++ body c abase epoch n) = _
      rw [infer_append, ih, local_summary]
      simp [join, List.replicate_succ']

theorem borrowed (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    CallLifetimeContract.borrowed env (trace c abase epoch n) =
      if n = 0 then [] else [(.data, 0)] := by
  rw [borrowed_exact, summary]
  cases n <;> simp [List.replicate_succ, List.eraseDups_cons]

/-- In a positive batch the final data lease is an input, not a returned ancilla. -/
theorem no_returns (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    returns env (trace c abase epoch (n + 1)) (memory c epoch (n + 1)) = [] := by
  rw [returns_exact, borrowed]
  simp [CallLifetimeContract.retained, memory, List.filter]

#verify_clean summary
#verify_clean borrowed
#verify_clean no_returns
end FormalRV.Examples.GadgetServices.BatchBorrowedFamily
