import FormalRV.Examples.GE2021Round.RepetitionResource
import FormalRV.QParamSpecSys.SSA.CompositionalSSA

/-! Historical SSA for arbitrary round counts. Each round reserves 728 fresh ancilla
names, even after physical release. Classical uniqueness comes from the actual protocol
execution, including the final batch decoder. -/
namespace FormalRV.Examples.GE2021Round.RepetitionSSA
open FormalRV.System.SysProg QParamSpecSys Resource
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def body (i : Nat) := (Repetition.body i).map
  (ClockTranslation.operation program.env (353800 * i))

theorem local_allocations : WholeTraceSSA.allocations program.env LeafInput.leafOps =
    (List.range 728).map (fun j ↦ ((.anc, j) : Lifetimes.Key)) := by rfl

theorem body_allocations (i : Nat) : WholeTraceSSA.allocations program.env (body i) =
    (List.range 728).map (fun j ↦ ((.anc, j + 728 * i) : Lifetimes.Key)) := by
  have retimed : WholeTraceSSA.allocations program.env (body i) =
      WholeTraceSSA.allocations program.env (Repetition.body i) := by
    simp only [body, WholeTraceSSA.allocations, List.flatMap_map,
      ClockTranslation.allocation, ClockTranslation.workspace]
  rw [retimed]
  unfold Repetition.body
  rw [(WholeTraceSSA.transported_histories
    (RegisterOffset.images program.env (Repetition.quantum i) (Repetition.classical i)
      LeafInput.leafOps)).1, local_allocations, List.map_map]
  rfl

theorem body_bounds (i : Nat) (key : Lifetimes.Key)
    (member : key ∈ WholeTraceSSA.allocations program.env (body i)) :
    728 * i ≤ key.2 ∧ key.2 < 728 * (i + 1) := by
  rw [body_allocations] at member
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp inside
  dsimp only
  omega

theorem earlier_bound (n : Nat) (key : Lifetimes.Key)
    (member : key ∈ WholeTraceSSA.allocations program.env (Repetition.operations n)) :
    key.2 < 728 * n := by
  change key ∈ ((List.range n).flatMap body).flatMap _ at member
  rw [List.flatMap_assoc] at member
  obtain ⟨i, inside, allocated⟩ := List.mem_flatMap.mp member
  have call := body_bounds i key allocated
  have bound := List.mem_range.mp inside
  omega

theorem allocations_unique (n : Nat) :
    (WholeTraceSSA.allocations program.env (Repetition.operations n)).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
      change (WholeTraceSSA.allocations program.env ((List.range (n + 1)).flatMap body)).Nodup
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      apply WholeTraceSSA.compose_allocations ih
      · rw [body_allocations]
        exact List.nodup_range.map (fun a b equal ↦
          Nat.add_right_cancel (Prod.mk.inj equal).2)
      · intro key earlier later
        have old := earlier_bound n key earlier
        have recent := body_bounds n key later
        omega

theorem all_allocations (n : Nat) :
    (WholeTraceSSA.allocations program.env (RepetitionServices.operations n)).Nodup := by
  rw [RepetitionServices.operations, RepetitionClosed.operations, WholeTraceSSA.allocations_append]
  change (WholeTraceSSA.allocations program.env (Repetition.operations n) ++ []).Nodup
  simpa only [List.append_nil] using allocations_unique n

theorem checked (n : Nat) (positive : 0 < n) :
    WholeTraceSSA.check program.env (RepetitionServices.operations n) = true := by
  obtain ⟨result, exactOps, _, _⟩ := RepetitionResource.certified n positive
  have records := ProtocolSSA.certificate_ssa result
  rw [exactOps] at records
  exact WholeTraceSSA.of_histories (all_allocations n) records

#verify_clean local_allocations
#verify_clean body_allocations
#verify_clean body_bounds
#verify_clean earlier_bound
#verify_clean allocations_unique
#verify_clean all_allocations
#verify_clean checked
end FormalRV.Examples.GE2021Round.RepetitionSSA
