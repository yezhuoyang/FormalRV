import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch
import FormalRV.QParamSpecSys.Services.IterationResources
import FormalRV.QParamSpecSys.Services.ClockServices

/-! A saved closed iteration proves arbitrarily many machine-admitted repetitions.
Execution uses the actual returned memory and protocol history; service admission uses translated
copies of the proved iteration reservation. This constructs physical certificates without
replaying the expanded interpreter. Source expansion, SSA and opaque-call admission are separate.
-/
namespace FormalRV.QParamSpecSys.ClosedIterationResources
open FormalRV.System.SysProg GadgetServices MachineContract
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {supply : Supply}
  {factories : List VerifiedResources.FactoryFootprint} {width bound period : Nat}

theorem certified
    (group : CertifiedGroup timing env (VerifiedResources.factoryDemand factories))
    (saved : ExecutionComposition.Certificate timing env group.ops
      (Lifetimes.initial (VerifiedResources.dataInputs width)) (Protocol.initial []) bound)
    (returned : ClosedExecutionEpoch.Boundary (VerifiedResources.dataInputs width) period bound
      saved.memoryAfter saved.protocolAfter)
    (nonempty : group.ops ≠ [])
    (recordFree : ∀ op ∈ group.ops, ProtocolFraming.traffic env op = [])
    (interval : group.reservation.startNs = 0 ∧ group.reservation.finishNs = period)
    (reserved : ∀ axis, group.reservation.profile.capacity axis ≤ capacity supply axis)
    (room : bound ≤ supply.qubits)
    (supported : group.ops.all (VerifiedResources.supported env) = true)
    (factoryFits : group.ops.all (VerifiedResources.factoryFits timing env factories) = true)
    (timed : group.ops.all (MachineContract.timed timing env) = true) (n : Nat) :
    ∃ result : VerifiedResources.Certificate timing env supply factories width
        (Materialize.asProgram ((List.range n).flatMap
          (fun i ↦ group.ops.map (ClockTranslation.operation env (i * period))))),
      result.ops = (List.range n).flatMap
          (fun i ↦ group.ops.map (ClockTranslation.operation env (i * period))) ∧
        AuthoredResourceSpec.Budget.check ⟨bound, n * period⟩ result = true := by
  obtain ⟨execution, boundary⟩ :=
    ClosedExecutionEpoch.iterations saved returned nonempty recordFree n
  let groups := fun i ↦ ClockTranslation.group (i * period) group
  have ordered : ((List.range n).map groups).Pairwise
      (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
    apply IterationResources.ordered_groups
    intro i j earlier _
    change group.reservation.finishNs + i * period ≤ group.reservation.startNs + j * period
    rw [interval.1, interval.2, Nat.zero_add]
    simpa only [Nat.succ_mul, Nat.add_comm] using
      (Nat.mul_le_mul_right period (Nat.succ_le_of_lt earlier))
  have profile : ∀ g ∈ (List.range n).map groups, ∀ axis,
      g.reservation.profile.capacity axis ≤ capacity supply axis := by
    intro g member axis
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact reserved axis
  have machine := machine_check_of_reservations ((List.range n).map groups)
    (ops := (List.range n).flatMap (fun i ↦ (groups i).ops))
    (by simp only [List.flatMap_map]; exact List.Perm.refl _) supply
    (fun axis time ↦ sequential_load_bound _ ordered axis time (capacity supply axis)
      (fun g member ↦ profile g member axis)) bound room
    (IterationResources.all_trips _ n _ (by
      intro i _; simpa only [groups, ClockTranslation.group, List.all_map] using timed))
  have closed : VerifiedResources.closed execution.memoryAfter = true := by
    apply List.all_eq_true.mpr
    intro lease member
    have present : lease.key ∈ VerifiedResources.dataInputs width := by
      rw [← boundary.keys]
      exact List.mem_map.mpr ⟨lease, member, rfl⟩
    obtain ⟨i, _, equal⟩ := List.mem_map.mp present
    change (lease.key.1 == Reg.data) = true
    rw [← equal]
    rfl
  let result := ExecutionComposition.verified execution
    (IterationResources.all_trips _ n _ (by
      intro i _; simpa only [List.all_map] using supported))
    (IterationResources.all_trips _ n _ (by
      intro i _; simpa only [List.all_map] using factoryFits)) closed boundary.complete machine
  refine ⟨result, rfl, ?_⟩
  have finish : TextResourceAudit.completionNs timing env result.ops ≤ n * period := by
    apply IterationResources.completion groups n
    intro i member
    change group.reservation.finishNs + i * period ≤ n * period
    rw [interval.2]
    simpa only [Nat.succ_mul, Nat.add_comm] using
      (Nat.mul_le_mul_right period (Nat.succ_le_of_lt member))
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨execution.peakBound,
    List.all_eq_true.mpr (fun window member ↦ decide_eq_true
      ((TextResourceAudit.completion_le_iff _ _ _ _).mp finish window member))⟩

#verify_clean certified
end FormalRV.QParamSpecSys.ClosedIterationResources
