import FormalRV.QParamSpecSys.Guarded.GuardedServiceAssembly

/-! Scheduling a scoped path keeps immutable operation occurrences. Local state proofs may be
interleaved using `ExecutionComposition.parallel`; service proofs stay in source order and are
transported through the exact permutation. Quantum commutation and opaque memory admission are
separate obligations: neither follows from a resource certificate. -/
namespace FormalRV.QParamSpecSys.GuardedScheduledResources
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint} {events : List Event}
  {reservation : Reservation}

/-- Overlapping child windows add their full profiles, including on skipped paths. -/
def parallelServices {a b : List Event} {left right : Reservation}
    (first : GuardedServiceAssembly.Implementation timing env factories left a)
    (second : GuardedServiceAssembly.Implementation timing env factories right b)
    (parent : Reservation) (ordered : parent.startNs ≤ parent.finishNs)
    (firstInside : parent.startNs ≤ left.startNs ∧ left.finishNs ≤ parent.finishNs)
    (secondInside : parent.startNs ≤ right.startNs ∧ right.finishNs ≤ parent.finishNs)
    (profiles : ∀ axis, left.profile.capacity axis + right.profile.capacity axis ≤
      parent.profile.capacity axis) :
    GuardedServiceAssembly.Implementation timing env factories parent (a ++ b) where
  ops := first.ops ++ second.ops
  reifies := reifies_append first.reifies second.reifies
  services := by
    let groups := [first.group, second.group]
    have inside : ∀ group ∈ groups, parent.startNs ≤ group.reservation.startNs ∧
        group.reservation.finishNs ≤ parent.finishNs := by
      intro group member
      simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact firstInside
      · exact secondInside
    have reserved : ∀ axis time, load groups axis time ≤ parent.load axis time := by
      intro axis time
      unfold Reservation.load
      split
      · exact (load_le_sum_profiles groups axis time).trans
          (by simpa [groups, GuardedServiceAssembly.Implementation.group] using profiles axis)
      · rename_i outside
        have zero : load groups axis time = 0 := by
          apply List.sum_eq_zero
          intro value member
          obtain ⟨group, found, rfl⟩ := List.mem_map.mp member
          have bounds := inside group found
          unfold Reservation.load
          rw [if_neg (by omega)]
        rw [zero]
    simpa only [groups, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      GuardedServiceAssembly.Implementation.group, composeWithin, compose] using
      (composeWithin groups parent ordered inside reserved).accepted
  supported := by simp only [List.all_append, first.supported, second.supported, Bool.and_self]
  factoryFits := by
    simp only [List.all_append, first.factoryFits, second.factoryFits, Bool.and_self]
  timed := by simp only [List.all_append, first.timed, second.timed, Bool.and_self]

/-- The state proof is for the scheduled list; services are for the exact scoped source path.
This constructor never reruns a caller's lifetime or protocol interpreter. -/
def certify {raw : List SysOp} {dataWidth bound : Nat} {supply : MachineContract.Supply}
    (reifies : Reifies events raw) (schedule : IndexedSchedule.Witness env raw)
    (state : ExecutionComposition.Certificate timing env
      (IndexedSchedule.select raw schedule.order)
      (Lifetimes.initial (VerifiedResources.dataInputs dataWidth)) (Protocol.initial []) bound)
    (service : GuardedServiceAssembly.Implementation timing env factories reservation events)
    (closed : VerifiedResources.closed state.memoryAfter = true)
    (complete : Protocol.complete state.protocolAfter = true)
    (qubits : bound ≤ supply.qubits)
    (profile : ∀ axis, reservation.profile.capacity axis ≤ MachineContract.capacity supply axis) :
    VerifiedResources.Certificate timing env supply factories dataWidth
      (Materialize.asProgram (IndexedSchedule.select raw schedule.order)) := by
  have same := SystemPathReification.unique reifies service.reifies
  have accounted : (IndexedSchedule.select raw schedule.order).Perm service.ops := by
    rw [← same]
    exact schedule.ops_perm
  have transport (test : SysOp → Bool) (accepted : service.ops.all test = true) :
      (IndexedSchedule.select raw schedule.order).all test = true := by
    exact List.all_eq_true.mpr fun op member ↦
      List.all_eq_true.mp accepted op (accounted.mem_iff.mp member)
  apply ExecutionComposition.verified state (transport _ service.supported)
    (transport _ service.factoryFits) closed complete
  apply machine_check_of_reservations [service.group]
    (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        GuardedServiceAssembly.Implementation.group] using accounted)
    supply ?_ bound qubits (transport _ service.timed)
  intro axis time
  simp only [load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    GuardedServiceAssembly.Implementation.group, Reservation.load]
  split
  · exact profile axis
  · exact Nat.zero_le _

/-- Completion is bounded after reordering, without changing any duration or timestamp. -/
theorem completion_bound {raw : List SysOp} (reifies : Reifies events raw)
    (schedule : IndexedSchedule.Witness env raw)
    (service : GuardedServiceAssembly.Implementation timing env factories reservation events) :
    TextResourceAudit.completionNs timing env (IndexedSchedule.select raw schedule.order) ≤
      reservation.finishNs := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  have same := SystemPathReification.unique reifies service.reifies
  have bounds := (TextResourceAudit.completion_le_iff _ _ _ _).mp
    (GuardedServiceAssembly.completion_bound service)
  intro window member
  apply bounds window
  obtain ⟨op, found, rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨op, same ▸ schedule.ops_perm.mem_iff.mp found, rfl⟩

#verify_clean parallelServices
#verify_clean certify
#verify_clean completion_bound
end FormalRV.QParamSpecSys.GuardedScheduledResources
