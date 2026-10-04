import FormalRV.Examples.CompactGuardedFrames.LaneState
import FormalRV.QParamSpecSys.Composition.ExecutionOrder

/-! Two independently proved lanes are merged using the existing stable interleaving rule.
The complete quantum and classical footprints are disjoint. The caller never reruns either
gadget interpreter, and the resulting physical peak includes both private ancilla capacities.
-/
namespace FormalRV.Examples.CompactGuardedFrames.FastState
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open CellResources LifetimeInterleaving
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def quantum (q n : Nat) : List Lifetimes.Key :=
  (.data, q) :: (List.range n).map (fun i ↦ (.anc, 2 * i + q))
def classical (q n : Nat) : List Protocol.RecordKey :=
  (List.range n).map (fun i ↦ (.c, 2 * i + q))

theorem cell_within (q n i time : Nat) (member : i < n) :
    (interface q (2 * i + q) time).footprint ⊆ quantum q n := by
  intro key present
  simp only [interface, GuardedCallInterface.Interface.footprint, List.singleton_append,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr member, rfl⟩)

theorem lane_quantum (variant : SourceSSA.Variant) (q start n : Nat) (choices : Nat → Bool) :
    covers env (quantum q n) (LaneState.scheduled variant q start n choices) := by
  intro op member key touched
  obtain ⟨i, inside, localMember⟩ := List.mem_flatMap.mp member
  exact cell_within q n i _ (List.mem_range.mp inside)
    (quantum_cover q (2 * i + q) _ (choices i) op localMember touched)

theorem lane_protocol (variant : SourceSSA.Variant) (q start n : Nat) (choices : Nat → Bool) :
    ProtocolInterleaving.Covers env (quantum q n) (classical q n)
      (LaneState.scheduled variant q start n choices) := by
  intro op member
  obtain ⟨i, inside, localMember⟩ := List.mem_flatMap.mp member
  have localPorts := protocol_cover q (2 * i + q) _ (choices i) op localMember
  have qCover := cell_within q n i (start + i * SourceSSA.period variant)
    (List.mem_range.mp inside)
  refine ⟨?_, fun key present ↦ qCover (localPorts.2.1 present),
    fun key present ↦ qCover (localPorts.2.2 present)⟩
  intro key touched
  obtain rfl := List.mem_singleton.mp (localPorts.1 touched)
  exact List.mem_map.mpr ⟨i, inside, rfl⟩

theorem quantum_separate (n : Nat) : List.Disjoint (quantum 0 n) (quantum 1 n) := by
  apply List.disjoint_left.mpr
  rintro ⟨reg, index⟩ left right
  cases reg <;> simp [quantum] at left right
  all_goals omega

theorem classical_separate (n : Nat) : List.Disjoint (classical 0 n) (classical 1 n) := by
  apply List.disjoint_left.mpr
  rintro ⟨reg, index⟩ left right
  simp [classical] at left right
  obtain ⟨i, _, _, iValue⟩ := left
  obtain ⟨j, _, _, jValue⟩ := right
  omega

def merged (n : Nat) (left right : Nat → Bool) : List SysOp :=
  InterleavingMerge.merge env (LaneState.scheduled .fast 0 0 n left)
    (LaneState.scheduled .fast 1 0 n right)

theorem execution (n : Nat) (left right : Nat → Bool) :
    ∃ checked : ExecutionComposition.Certificate timing env (merged n left right)
        (Lifetimes.initial (VerifiedResources.dataInputs 2)) (Protocol.initial []) 4,
      VerifiedResources.closed checked.memoryAfter = true ∧
        Protocol.complete checked.protocolAfter = true := by
  obtain ⟨a, aReturn, _⟩ := LaneState.every_count .fast n 0 0 left
  obtain ⟨b, bReturn, _⟩ := LaneState.every_count .fast n 1 0 right
  have chronological := ExecutionOrder.merged a b rfl
  obtain ⟨result, memory, records, routes⟩ := ExecutionComposition.parallel a b
    (quantum_separate n) (classical_separate n) (InterleavingMerge.merge_weave env _ _)
    (lane_quantum .fast 0 0 n left) (lane_quantum .fast 1 0 n right)
    (by simp [within, Lifetimes.initial, quantum])
    (by simp [within, Lifetimes.initial, quantum])
    (by decide +kernel) (by decide +kernel)
    (globalMemory := Lifetimes.initial (VerifiedResources.dataInputs 2))
    (globalProtocol := Protocol.initial []) (bound := 4)
    (by exact List.Perm.refl _) (by decide +kernel) (by decide +kernel)
    (lane_protocol .fast 0 0 n left) (lane_protocol .fast 1 0 n right)
    (by simp [ProtocolInterleaving.Within, Protocol.initial])
    (by simp [ProtocolInterleaving.Within, Protocol.initial])
    (List.Perm.refl []) (List.Perm.refl []) chronological chronological
  refine ⟨result, ?_, ?_⟩
  · have keys := memory.map Lifetimes.Lease.key
    rw [List.map_append, aReturn.keys, bReturn.keys] at keys
    have same : (result.memoryAfter.live.map Lifetimes.Lease.key).all
        (fun key ↦ key.1 == .data) = true := by rw [keys.all_eq]; rfl
    simpa only [VerifiedResources.closed, List.all_map, Function.comp_def] using same
  · unfold Protocol.complete
    rw [records.all_eq, List.all_append]
    exact congrArg₂ (· && ·) aReturn.complete bReturn.complete

#verify_clean cell_within
#verify_clean lane_quantum
#verify_clean lane_protocol
#verify_clean quantum_separate
#verify_clean classical_separate
#verify_clean execution
end FormalRV.Examples.CompactGuardedFrames.FastState
