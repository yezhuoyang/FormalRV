import FormalRV.Examples.CompactGuardedFrames.CellResources
import FormalRV.QParamSpecSys.CallLeases.LifetimeInputOrder
import FormalRV.QParamSpecSys.Closed.ClosedExecutionFamilies

/-! A guarded cell runs with the caller's other data qubit retained. The local execution proof
is framed, including its peak, then transported to the caller's original lease order. This
wrapper reserves two data qubits and one private ancilla; it never reruns the gadget interpreter.
-/
namespace FormalRV.Examples.CompactGuardedFrames.SerialCell
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open CellResources ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def inputs : List Lifetimes.Key := [(.data, 0), (.data, 1)]
def port (side : Bool) : Nat := if side then 1 else 0
def other (side : Bool) : Nat := if side then 0 else 1
def foreign (side : Bool) : List Lifetimes.Lease := [⟨(.data, other side), 0⟩]

theorem apart (side : Bool) (slot : Nat) (chosen : Bool) :
    LifetimeFraming.apart env (foreign side) (ops (port side) slot 0 chosen) := by
  intro op member key touched
  have covered := quantum_cover (port side) slot 0 chosen op member touched
  simp only [interface, GuardedCallInterface.Interface.footprint, List.singleton_append,
    List.mem_cons, List.not_mem_nil, or_false] at covered
  rcases covered with rfl | rfl
  · cases side <;> simp [foreign, port, other]
  · simp [foreign]

theorem private_only (q slot : Nat) (chosen : Bool) :
    ∀ op ∈ ops q slot 0 chosen, LifetimeInputOrder.privateOnly env inputs op := by
  cases chosen <;>
    simp [ops, CellResources.measure, decode, selector, allocate, pulse, release, site, band,
      LifetimeInputOrder.privateOnly, inputs, Lifetimes.releasedKeys,
      Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.keysOf, Lifetimes.siteKeys,
      siteKeysAt, nexpr_eval]

theorem wrapped (n : Nat) (side : Bool) (slot : Nat) (chosen : Bool) :
    ∃ checked : ExecutionComposition.Certificate timing env (ops (port side) slot 0 chosen)
        (Lifetimes.initial inputs) (Protocol.initial []) 3,
      Boundary inputs 3500 3 checked.memoryAfter checked.protocolAfter ∧
        checked.protocolAfter = ⟨[record slot 0], [], tick 0 chosen⟩ := by
  let localProof := (implementation n (port side) slot 0 chosen).body.execution
  have framed := LifetimeFraming.run_framed localProof.lifetime (apart side slot chosen)
  have initial : LifetimeLeaseRefinement.Equivalent (Lifetimes.initial inputs)
      (LifetimeFraming.framed (foreign side) (Lifetimes.initial [(.data, port side)])) := by
    refine ⟨?_, rfl, rfl⟩
    cases side <;> decide +kernel
  obtain ⟨after, ran, related⟩ := LifetimeInputOrder.run_permuted framed initial
  have peak : after.peak ≤ 3 := by
    rw [related.peak]
    cases chosen <;> simp [LifetimeFraming.framed, foreign, localProof, implementation, memory]
  have keys : (after.live.map Lifetimes.Lease.key).Perm inputs := by
    have mapped := related.live.map Lifetimes.Lease.key
    have exactKeys : (after.live.map Lifetimes.Lease.key).Perm
        [(.data, other side), (.data, port side)] := by
      simpa only [LifetimeFraming.framed, foreign, localProof, implementation, memory,
        List.map_append, List.map_cons, List.map_nil, List.singleton_append] using mapped
    exact exactKeys.trans (by cases side <;> decide +kernel)
  have returned := LifetimeInputOrder.returned_order ran (private_only (port side) slot chosen)
    (by rfl) keys
  let checked : ExecutionComposition.Certificate timing env (ops (port side) slot 0 chosen)
      (Lifetimes.initial inputs) (Protocol.initial []) 3 :=
    ⟨after, localProof.protocolAfter, ran, localProof.protocol, peak⟩
  refine ⟨checked, ⟨returned, ?_, ?_, ?_, peak, ?_, rfl⟩, rfl⟩
  · intro lease member
    have inReference := related.live.mem_iff.mp member
    simp only [LifetimeFraming.framed, foreign, localProof, implementation, memory,
      List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at inReference
    rcases inReference with rfl | rfl <;> simp
  · rw [related.clock]
    change tick 0 chosen ≤ 3500
    cases chosen <;> decide +kernel
  · change inputs.length ≤ after.peak
    rw [related.peak]
    cases chosen <;> simp [LifetimeFraming.framed, foreign, localProof, implementation,
      memory, inputs]
  · change tick 0 chosen ≤ 3500
    cases chosen <;> decide +kernel

noncomputable def saved (n : Nat) (side : Bool) (slot : Nat) (chosen : Bool) :
    ExecutionComposition.Certificate timing env (ops (port side) slot 0 chosen)
      (Lifetimes.initial inputs) (Protocol.initial []) 3 :=
  Classical.choose (wrapped n side slot chosen)

theorem returned (n : Nat) (side : Bool) (slot : Nat) (chosen : Bool) :
    Boundary inputs 3500 3 (saved n side slot chosen).memoryAfter
      (saved n side slot chosen).protocolAfter :=
  (Classical.choose_spec (wrapped n side slot chosen)).1

theorem protocol_after (n : Nat) (side : Bool) (slot : Nat) (chosen : Bool) :
    (saved n side slot chosen).protocolAfter = ⟨[record slot 0], [], tick 0 chosen⟩ :=
  (Classical.choose_spec (wrapped n side slot chosen)).2

#verify_clean apart
#verify_clean private_only
#verify_clean wrapped
#verify_clean saved
#verify_clean returned
#verify_clean protocol_after
end FormalRV.Examples.CompactGuardedFrames.SerialCell
