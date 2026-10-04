import FormalRV.QParamSpecSys.Instrument.SystemPathReification
import FormalRV.QParamSpecSys.Guarded.GuardedStateAssembly
import FormalRV.QParamSpecSys.Services.GadgetServiceComposition
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Local service proofs are bound to the same scoped source events as state proofs. The
canonical reification uniqueness theorem joins them without re-executing a whole caller.
Reservations are full windows; bandwidths retain the canonical quantity/duration semantics. -/
namespace FormalRV.QParamSpecSys.GuardedServiceAssembly
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace GadgetServices
set_option autoImplicit false

structure Implementation (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (reservation : Reservation)
    (events : List Event) where
  ops : List SysOp
  reifies : Reifies events ops
  services : GadgetServices.check timing env (VerifiedResources.factoryDemand factories)
    reservation ops = true
  supported : ops.all (VerifiedResources.supported env) = true
  factoryFits : ops.all (VerifiedResources.factoryFits timing env factories) = true
  timed : ops.all (MachineContract.timed timing env) = true

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint} {reservation : Reservation}
  {events : List Event}

def Implementation.group (implementation : Implementation timing env factories reservation events) :
    CertifiedGroup timing env (VerifiedResources.factoryDemand factories) :=
  ⟨reservation, implementation.ops, implementation.services⟩

def empty (reservation : Reservation) (ordered : reservation.startNs ≤ reservation.finishNs) :
    Implementation timing env factories reservation [] where
  ops := []
  reifies := .nil
  services := by
    simp [GadgetServices.check, MachineContract.traceWindows, Laws.peakSpec, ordered]
  supported := rfl
  factoryFits := rfl
  timed := rfl

theorem sequential_reservations
    (groups : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (parent : Reservation)
    (inside : ∀ group ∈ groups, parent.startNs ≤ group.reservation.startNs ∧
      group.reservation.finishNs ≤ parent.finishNs)
    (ordered : groups.Pairwise (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs))
    (profiles : ∀ group ∈ groups, ∀ axis,
      group.reservation.profile.capacity axis ≤ parent.profile.capacity axis)
    (axis : MachineContract.Axis) (time : Nat) : load groups axis time ≤ parent.load axis time := by
  unfold Reservation.load
  split
  · exact sequential_load_bound groups ordered axis time _
      (fun group member ↦ profiles group member _)
  · rename_i outside
    have zero : load groups axis time = 0 := by
      apply List.sum_eq_zero
      intro value member
      obtain ⟨group, found, rfl⟩ := List.mem_map.mp member
      have bounds := inside group found
      unfold Reservation.load
      rw [if_neg (by omega)]
    rw [zero]

/-- Sequential windows reuse the declared capacities; work is not added across time. -/
def sequential {a b : List Event} {left right : Reservation}
    (first : Implementation timing env factories left a)
    (second : Implementation timing env factories right b)
    (parent : Reservation) (ordered : parent.startNs ≤ parent.finishNs)
    (firstInside : parent.startNs ≤ left.startNs ∧ left.finishNs ≤ parent.finishNs)
    (secondInside : parent.startNs ≤ right.startNs ∧ right.finishNs ≤ parent.finishNs)
    (separated : left.finishNs ≤ right.startNs)
    (firstProfile : ∀ axis, left.profile.capacity axis ≤ parent.profile.capacity axis)
    (secondProfile : ∀ axis, right.profile.capacity axis ≤ parent.profile.capacity axis) :
    Implementation timing env factories parent (a ++ b) where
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
    have profiles : ∀ group ∈ groups, ∀ axis,
        group.reservation.profile.capacity axis ≤ parent.profile.capacity axis := by
      intro group member
      simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact firstProfile
      · exact secondProfile
    have chain : groups.Pairwise (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
      simpa [groups, Implementation.group] using separated
    simpa only [groups, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Implementation.group, composeWithin, compose] using
      (composeWithin groups parent ordered inside
        (sequential_reservations groups parent inside chain profiles)).accepted
  supported := by simp only [List.all_append, first.supported, second.supported, Bool.and_self]
  factoryFits := by
    simp only [List.all_append, first.factoryFits, second.factoryFits, Bool.and_self]
  timed := by simp only [List.all_append, first.timed, second.timed, Bool.and_self]

theorem completion_bound
    (implementation : Implementation timing env factories reservation events) :
    TextResourceAudit.completionNs timing env implementation.ops ≤ reservation.finishNs := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  have accepted := implementation.services
  simp only [GadgetServices.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at accepted
  exact fun window member ↦ (accepted.1.2 window member).2

/-- State and service proofs are joined only after proving exact operation-list agreement. -/
def certify {dataWidth bound : Nat} {supply : MachineContract.Supply}
    (state : LocalImplementation timing env
      (Lifetimes.initial (VerifiedResources.dataInputs dataWidth)) (Protocol.initial [])
      bound events)
    (service : Implementation timing env factories reservation events)
    (closed : VerifiedResources.closed state.execution.memoryAfter = true)
    (complete : Protocol.complete state.execution.protocolAfter = true)
    (qubits : bound ≤ supply.qubits)
    (profile : ∀ axis, reservation.profile.capacity axis ≤ MachineContract.capacity supply axis) :
    VerifiedResources.Certificate timing env supply factories dataWidth
      (Materialize.asProgram state.ops) := by
  have same := SystemPathReification.unique state.reifies service.reifies
  apply ExecutionComposition.verified state.execution
  · rw [same]; exact service.supported
  · rw [same]; exact service.factoryFits
  · exact closed
  · exact complete
  · rw [same]
    apply machine_check_of_reservations [service.group]
      (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Implementation.group]
          using List.Perm.refl service.ops)
      supply ?_ bound qubits service.timed
    intro axis time
    simp only [load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Implementation.group, Reservation.load]
    split
    · exact profile axis
    · exact Nat.zero_le _

theorem same_completion {memory : Lifetimes.Ledger} {protocol : Protocol.State} {bound : Nat}
    (state : LocalImplementation timing env memory protocol bound events)
    (service : Implementation timing env factories reservation events) :
    TextResourceAudit.completionNs timing env state.ops ≤ reservation.finishNs := by
  rw [SystemPathReification.unique state.reifies service.reifies]
  exact completion_bound service

#verify_clean Implementation.group
#verify_clean empty
#verify_clean sequential_reservations
#verify_clean sequential
#verify_clean completion_bound
#verify_clean certify
#verify_clean same_completion
end FormalRV.QParamSpecSys.GuardedServiceAssembly
