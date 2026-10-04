import FormalRV.QParamSpecSys.Composition.ExecutionComposition

/-! Repeat certified gadget transformers while preserving returned leases, records, and routes.
Iteration proofs concern one indexed invocation; the global execution is constructed by induction.
-/
namespace FormalRV.QParamSpecSys.ExecutionIterations
open FormalRV.System.SysProg ExecutionComposition
set_option autoImplicit false

/-- A finite loop reuses local certificates and exact boundary states, including peak history. -/
theorem iterations {timing : SysParams} {env : String → Nat} {bound : Nat}
    (body : Nat → List SysOp) (memory : Nat → Lifetimes.Ledger)
    (protocol : Nat → Protocol.State) (initialPeak : (memory 0).peak ≤ bound) (n : Nat)
    (callee : ∀ i, i < n → Certificate timing env (body i) (memory i) (protocol i) bound)
    (memoryOut : ∀ i h, (callee i h).memoryAfter = memory (i + 1))
    (protocolOut : ∀ i h, (callee i h).protocolAfter = protocol (i + 1)) :
    ∃ result : Certificate timing env ((List.range n).flatMap body)
      (memory 0) (protocol 0) bound,
      result.memoryAfter = memory n ∧ result.protocolAfter = protocol n := by
  induction n with
  | zero =>
    exact ⟨⟨memory 0, protocol 0, rfl, rfl, initialPeak⟩, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨prior, memoryPrefix, protocolPrefix⟩ :=
      ih (fun i h ↦ callee i (Nat.lt_succ_of_lt h))
        (fun i h ↦ memoryOut i (Nat.lt_succ_of_lt h))
        (fun i h ↦ protocolOut i (Nat.lt_succ_of_lt h))
    let last := callee n (Nat.lt_succ_self n)
    refine ⟨{
      memoryAfter := last.memoryAfter
      protocolAfter := last.protocolAfter
      lifetime := ?_
      protocol := ?_
      peakBound := last.peakBound }, memoryOut _ _, protocolOut _ _⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Lifetimes.run_append, prior.lifetime]
      simpa only [Option.bind_some, memoryPrefix] using last.lifetime
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Protocol.run_append, prior.protocol]
      simpa only [Option.bind_some, protocolPrefix] using last.protocol

#verify_clean iterations
end FormalRV.QParamSpecSys.ExecutionIterations
