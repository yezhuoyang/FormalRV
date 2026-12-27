import FormalRV.QParamSpecSys.Services.GadgetServices

/-!
# Composing gadget service certificates

This module lets caller proofs use child reservations and their certificates without inspecting child
bodies: `windows_within_parent`, `composeWithin`, `load_le_sum_profiles`, `parallel_load_bound` and
`sequential_load_bound`.
-/
namespace FormalRV.QParamSpecSys.GadgetServices
open FormalRV.System.SysProg MachineContract

theorem windows_within_parent {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    (parent : Reservation)
    (contained : ∀ group ∈ groups, parent.startNs ≤ group.reservation.startNs ∧
      group.reservation.finishNs ≤ parent.finishNs) :
    ∀ window ∈ traceWindows timing env (groups.flatMap CertifiedGroup.ops),
      parent.startNs ≤ window.1 ∧ window.2.1 ≤ parent.finishNs := by
  intro window member
  obtain ⟨op, opInFlat, rfl⟩ := List.mem_map.mp member
  obtain ⟨group, groupMember, opMember⟩ := List.mem_flatMap.mp opInFlat
  have accepted := group.accepted
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  have localBounds := accepted.1.2 _ (List.mem_map.mpr ⟨op, opMember, rfl⟩)
  have outerBounds := contained group groupMember
  exact ⟨outerBounds.1.trans localBounds.1, localBounds.2.trans outerBounds.2⟩

/-- Only child interval containment and summed profiles are obligations at the call boundary. -/
def composeWithin {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (parent : Reservation)
    (ordered : parent.startNs ≤ parent.finishNs)
    (contained : ∀ group ∈ groups, parent.startNs ≤ group.reservation.startNs ∧
      group.reservation.finishNs ≤ parent.finishNs)
    (reserved : ∀ axis time, load groups axis time ≤ parent.load axis time) :
    CertifiedGroup timing env extra :=
  compose groups parent ordered (windows_within_parent groups parent contained) reserved

theorem load_le_sum_profiles {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    (axis : Axis) (time : Nat) :
    load groups axis time ≤ (groups.map (fun g ↦ g.reservation.profile.capacity axis)).sum := by
  induction groups with
  | nil => simp [load]
  | cons group groups ih =>
      simp only [load, List.map_cons, List.sum_cons]
      apply Nat.add_le_add _ ih
      unfold Reservation.load
      split <;> omega

/-- Any number of simultaneous calls fits when their complete profiles sum to the supply. -/
theorem parallel_load_bound {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    (supply : Supply)
    (budget : ∀ axis, (groups.map (fun g ↦ g.reservation.profile.capacity axis)).sum ≤
      capacity supply axis) (axis : Axis) (time : Nat) :
    load groups axis time ≤ capacity supply axis :=
  (load_le_sum_profiles groups axis time).trans (budget axis)

/-- Repeated nonoverlapping calls reuse service slots; their costs do not add across time. -/
theorem sequential_load_bound {timing : SysParams} {env : String → Nat}
    {extra : Axis → SysOp → Nat} (groups : List (CertifiedGroup timing env extra))
    (ordered : groups.Pairwise (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs))
    (axis : Axis) (time bound : Nat)
    (budget : ∀ group ∈ groups, group.reservation.profile.capacity axis ≤ bound) :
    load groups axis time ≤ bound := by
  induction groups with
  | nil => simp [load]
  | cons group groups ih =>
      obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
      have tailBound := ih rest (fun g member ↦ budget g (by simp [member]))
      simp only [load, List.map_cons, List.sum_cons]
      by_cases active : group.reservation.startNs ≤ time ∧ time < group.reservation.finishNs
      · have tailZero : (groups.map (fun g ↦ g.reservation.load axis time)).sum = 0 := by
          apply List.sum_eq_zero
          intro value member
          obtain ⟨g, groupMember, rfl⟩ := List.mem_map.mp member
          have later := before g groupMember
          simp only [Reservation.load]
          split <;> omega
        rw [tailZero, Nat.add_zero, Reservation.load, ite_eq_left active]
        exact budget group (by simp)
      · simpa only [Reservation.load, ite_eq_right active, Nat.zero_add] using! tailBound

#verify_clean windows_within_parent
#verify_clean composeWithin
#verify_clean parallel_load_bound
#verify_clean sequential_load_bound
end FormalRV.QParamSpecSys.GadgetServices
