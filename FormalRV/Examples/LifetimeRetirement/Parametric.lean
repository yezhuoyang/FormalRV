import FormalRV.QParamSpecSys.CallMemory.CallRetirement
import FormalRV.QParamSpecSys.SSA.CompositionalSSA
import FormalRV.Examples.GadgetServices.BatchStorageFamily

/-! Retirement for arbitrary batch lengths, addresses, epochs, and admitted machine timings.
The proof uses the existing symbolic batch storage contract and does not unroll the loop. -/

namespace FormalRV.Examples.LifetimeRetirement.Parametric

open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open FormalRV.Examples.GadgetServices MachineBatchFamily

theorem allocation_history (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    WholeTraceSSA.allocations env (trace c abase epoch n) =
      (List.range n).map (fun i ↦ (Reg.anc, abase + i)) := by
  simp [WholeTraceSSA.allocations, trace, List.flatMap_assoc, body,
    BatchMemoryFamily.operation, SingleGateCall.operation, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, nexpr_eval]
  exact List.flatMap_pure_eq_map _ _

theorem no_record_writes (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    ProtocolSSA.writes env (trace c abase epoch n) = [] := by
  simp [ProtocolSSA.writes, trace, List.flatMap_assoc, body,
    BatchMemoryFamily.operation, SingleGateCall.operation, Protocol.recordKeys]

theorem ssa (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    WholeTraceSSA.check env (trace c abase epoch n) = true := by
  apply WholeTraceSSA.complete
  simp only [WholeTraceSSA.identities, allocation_history, no_record_writes,
    List.map_nil, List.append_nil, List.map_map]
  apply List.Nodup.map _ List.nodup_range
  intro a b same
  have indices := congrArg WholeTraceSSA.Identity.index same
  change abase + a = abase + b at indices
  omega

/-- Caller scopes reserve distinct historical names, even after physical capacity is released. -/
theorem scopes_disjoint (c : Context) (env : String → Nat)
    (abase bbase aepoch bepoch n m : Nat) (apart : abase + n ≤ bbase) :
    List.Disjoint (WholeTraceSSA.identities env (trace c abase aepoch n))
      (WholeTraceSSA.identities env (trace c bbase bepoch m)) := by
  simp only [WholeTraceSSA.identities, allocation_history, no_record_writes,
    List.map_nil, List.append_nil, List.map_map]
  intro key left right
  obtain ⟨i, hi, sameLeft⟩ := List.mem_map.mp left
  obtain ⟨j, hj, sameRight⟩ := List.mem_map.mp right
  have indices := congrArg WholeTraceSSA.Identity.index (sameLeft.trans sameRight.symm)
  change abase + i = bbase + j at indices
  have limit := List.mem_range.mp hi
  omega

/-- Any number of varying child batches compose using only their reserved name intervals. -/
theorem nested_ssa {α : Type} (c : Context) (env : String → Nat) (clients : List α)
    (base epoch count : α → Nat)
    (apart : clients.Pairwise (fun a b ↦ base a + count a ≤ base b)) :
    WholeTraceSSA.check env
      (clients.flatMap (fun a ↦ trace c (base a) (epoch a) (count a))) = true := by
  apply WholeTraceSSA.flatMap_checked (fun a _ ↦ ssa c env (base a) (epoch a) (count a))
  exact apart.imp (fun h ↦ scopes_disjoint c env _ _ _ _ _ _ h)

/-- The named gadget contract handles its own retirement for every symbolic instance. -/
theorem every_local_release (c : Context) (env : String → Nat) (abase epoch n : Nat)
    (fields : List (String × Nat)) (name : String) (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (namedReturn : CallLifetimeContract.returnCount fields name = some 0)
    (space : 2 ≤ budget.qubits) (time : n * period c ≤ budget.runtimeNs)
    (position : Fin (CallLifetimeContract.ordered env (trace c abase epoch n)).length)
    (key : Lifetimes.Key)
    (returned : key ∈ Lifetimes.releasedKeys env
      ((CallLifetimeContract.ordered env (trace c abase epoch n)).get position)) :
    (∀ op ∈ (CallLifetimeContract.ordered env (trace c abase epoch n)).drop (position.val + 1),
      key ∉ LifetimeFrame.touched env op) ∧
      key ∉ PoolRealization.liveKeys (BatchStorageFamily.ledger c epoch n) := by
  apply CallRetirement.retired_at
    (BatchStorageFamily.storage c env abase epoch n fields name budget named namedReturn space time)
    _ position key returned
  rw [BatchStorageFamily.ordered]
  exact ssa c env abase epoch n

#verify_clean allocation_history
#verify_clean no_record_writes
#verify_clean ssa
#verify_clean scopes_disjoint
#verify_clean nested_ssa
#verify_clean every_local_release

end FormalRV.Examples.LifetimeRetirement.Parametric
