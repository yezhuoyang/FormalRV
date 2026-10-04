import FormalRV.QParamSpecSys.Services.GadgetServiceComposition

/-! Package nonoverlapping child reservations as one opaque service contract. Only intervals
and profiles are inspected at this boundary; child operation lists are never evaluated. -/
namespace FormalRV.QParamSpecSys.SequentialServiceContract
open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false

theorem reserved {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (parent : Reservation)
    (ordered : groups.Pairwise (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs))
    (contained : ∀ item ∈ groups, parent.startNs ≤ item.reservation.startNs ∧
      item.reservation.finishNs ≤ parent.finishNs)
    (fits : ∀ item ∈ groups, ∀ axis,
      item.reservation.profile.capacity axis ≤ parent.profile.capacity axis) :
    ∀ axis time, load groups axis time ≤ parent.load axis time := by
  intro axis time
  unfold Reservation.load
  split
  · exact sequential_load_bound groups ordered axis time _
      (fun item member ↦ fits item member axis)
  · rename_i outside
    have zero : load groups axis time = 0 := by
      apply List.sum_eq_zero
      intro value member
      obtain ⟨item, present, rfl⟩ := List.mem_map.mp member
      have inside := contained item present
      unfold Reservation.load
      rw [if_neg (by omega)]
    rw [zero]

def compose {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (groups : List (CertifiedGroup timing env extra)) (parent : Reservation)
    (valid : parent.startNs ≤ parent.finishNs)
    (ordered : groups.Pairwise (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs))
    (contained : ∀ item ∈ groups, parent.startNs ≤ item.reservation.startNs ∧
      item.reservation.finishNs ≤ parent.finishNs)
    (fits : ∀ item ∈ groups, ∀ axis,
      item.reservation.profile.capacity axis ≤ parent.profile.capacity axis) :
    CertifiedGroup timing env extra :=
  composeWithin groups parent valid contained (reserved groups parent ordered contained fits)

#verify_clean reserved
#verify_clean compose
end FormalRV.QParamSpecSys.SequentialServiceContract
