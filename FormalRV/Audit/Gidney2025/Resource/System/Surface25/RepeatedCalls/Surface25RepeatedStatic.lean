import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedProtocol
import FormalRV.QParamSpecSys.RegisterOffsetAdmission
import FormalRV.QParamSpecSys.IterationResources

/-! Global physical instruction admission and historical allocation SSA for repeated calls.
Each call uses 624 fresh ancilla names while reusing physical storage; released names never
become fresh again. Record uniqueness follows from the actual composed protocol execution. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedStatic
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds Surface25RepeatedProtocol
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem body_supported (i : Nat) : (body i).all (VerifiedResources.supported program.env) = true := by
  apply List.all_eq_true.mpr
  intro op member
  change op ∈ (Surface25RegisterFamily.relocated (quantum i) (classical i)).map
    (ClockTranslation.operation program.env (212175 * i)) at member
  obtain ⟨moved, present, equal⟩ := List.mem_map.mp member
  subst op
  change moved ∈ Surface25Trace.ops.map
    (RegisterOffset.operation program.env (quantum i) (classical i)) at present
  obtain ⟨source, inside, equal⟩ := List.mem_map.mp present
  subst moved
  change VerifiedResources.supported program.env
    (RegisterOffset.operation program.env (quantum i) (classical i) source) = true
  rw [RegisterOffsetAdmission.supported]
  exact List.all_eq_true.mp Surface25PhysicalChecks.supported source inside

theorem body_factories (i : Nat) :
    (body i).all (VerifiedResources.factoryFits timing program.env factories) = true := by
  apply List.all_eq_true.mpr
  intro op member
  change op ∈ (Surface25RegisterFamily.relocated (quantum i) (classical i)).map
    (ClockTranslation.operation program.env (212175 * i)) at member
  obtain ⟨moved, present, equal⟩ := List.mem_map.mp member
  subst op
  change moved ∈ Surface25Trace.ops.map
    (RegisterOffset.operation program.env (quantum i) (classical i)) at present
  obtain ⟨source, inside, equal⟩ := List.mem_map.mp present
  subst moved
  change VerifiedResources.factoryFits timing program.env factories
    (RegisterOffset.operation program.env (quantum i) (classical i) source) = true
  rw [RegisterOffsetAdmission.factory]
  exact List.all_eq_true.mp Surface25PhysicalChecks.factories source inside

theorem supported (n : Nat) : (operations n).all (VerifiedResources.supported program.env) = true :=
  IterationResources.all_trips body n _ (fun i _ ↦ body_supported i)

theorem factory_contracts (n : Nat) :
    (operations n).all (VerifiedResources.factoryFits timing program.env factories) = true :=
  IterationResources.all_trips body n _ (fun i _ ↦ body_factories i)

theorem body_allocations (i : Nat) : WholeTraceSSA.allocations program.env (body i) =
    (List.range 624).map (fun j ↦ ((.anc, j + 624 * i) : Lifetimes.Key)) := by
  have retimed : WholeTraceSSA.allocations program.env (body i) =
      WholeTraceSSA.allocations program.env (Surface25RegisterFamily.relocated (quantum i) (classical i)) := by
    simp only [body, Surface25ProtocolHistory.scheduledOps, WholeTraceSSA.allocations,
      List.flatMap_map, ClockTranslation.allocation, ClockTranslation.workspace]
  rw [retimed]
  unfold Surface25RegisterFamily.relocated
  rw [(WholeTraceSSA.transported_histories
    (RegisterOffset.images program.env (quantum i) (classical i) Surface25Trace.ops)).1,
    Surface25PhysicalChecks.allocations_exact, List.map_map]
  rfl

theorem body_allocation_bounds (i : Nat) (key : Lifetimes.Key)
    (member : key ∈ WholeTraceSSA.allocations program.env (body i)) :
    624 * i ≤ key.2 ∧ key.2 < 624 * (i + 1) := by
  rw [body_allocations] at member
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp inside
  dsimp only
  omega

theorem allocation_bound (n : Nat) (key : Lifetimes.Key)
    (member : key ∈ WholeTraceSSA.allocations program.env (operations n)) : key.2 < 624 * n := by
  change key ∈ ((List.range n).flatMap body).flatMap _ at member
  rw [List.flatMap_assoc] at member
  obtain ⟨i, inside, allocated⟩ := List.mem_flatMap.mp member
  have call := body_allocation_bounds i key allocated
  have bound := List.mem_range.mp inside
  omega

theorem allocations_unique (n : Nat) :
    (WholeTraceSSA.allocations program.env (operations n)).Nodup := by
  induction n with
  | zero => simp [operations, WholeTraceSSA.allocations]
  | succ n ih =>
    unfold operations at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply WholeTraceSSA.compose_allocations ih
      (WholeTraceSSA.all_allocations_unique
        (Surface25RegisterFamily.local_ssa (quantum n) (classical n) (212175 * n)))
    intro key earlier later
    have old := allocation_bound n key earlier
    have recent := body_allocation_bounds n key later
    omega

theorem ssa (n : Nat) : WholeTraceSSA.check program.env (operations n) = true :=
  WholeTraceSSA.of_histories (allocations_unique n) (no_duplicate_writes n)

#verify_clean body_supported
#verify_clean body_factories
#verify_clean supported
#verify_clean factory_contracts
#verify_clean body_allocations
#verify_clean body_allocation_bounds
#verify_clean allocation_bound
#verify_clean allocations_unique
#verify_clean ssa
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedStatic
