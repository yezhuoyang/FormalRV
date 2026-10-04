import FormalRV.QParamSpecSys.Composition.ExecutionIterations

/-! A Hoare-style finite loop rule whose intermediate ledgers need not be supplied.
The local indexed transformer constructs each next state; no loop body is evaluated here. -/
namespace FormalRV.QParamSpecSys.ExecutionLoopInvariant
open FormalRV.System.SysProg ExecutionComposition
set_option autoImplicit false

theorem run {timing : SysParams} {env : String → Nat} {bound n : Nat}
    {memory : Lifetimes.Ledger} {history : Protocol.State}
    (body : Nat → List SysOp) (invariant : Nat → Lifetimes.Ledger → Protocol.State → Prop)
    (initial : invariant 0 memory history) (peak : memory.peak ≤ bound)
    (step : ∀ i, i < n → ∀ before records, invariant i before records →
      ∃ result : Certificate timing env (body i) before records bound,
        invariant (i+1) result.memoryAfter result.protocolAfter) :
    ∃ result : Certificate timing env ((List.range n).flatMap body) memory history bound,
      invariant n result.memoryAfter result.protocolAfter := by
  induction n with
  | zero => exact ⟨⟨memory, history, rfl, rfl, peak⟩, initial⟩
  | succ n ih =>
    obtain ⟨prior, ready⟩ := ih (fun i h ↦ step i (Nat.lt_succ_of_lt h))
    obtain ⟨last, returned⟩ := step n (Nat.lt_succ_self n) _ _ ready
    have combined : ∃ result : Certificate timing env
        ((List.range n).flatMap body ++ body n) memory history bound,
        invariant (n+1) result.memoryAfter result.protocolAfter :=
      ⟨ExecutionComposition.sequential prior last, returned⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact combined

#verify_clean run
end FormalRV.QParamSpecSys.ExecutionLoopInvariant
