import FormalRV.QParamSpecSys.Services.GadgetServiceComposition
import FormalRV.QParamSpecSys.Services.GadgetServiceSpec

/-!
# Finite admission of full-call reservation loads

This module admits the full-call reservation loads finitely, sampled at their starts: `fits` with
`fits_sound`, `parentFits` with `parentFits_sound`, and `composed`.
-/
namespace FormalRV.QParamSpecSys.ReservationAdmission
open FormalRV.System.SysProg MachineContract GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
abbrev Group := CertifiedGroup timing env extra

def fits (groups : List (Group (timing := timing) (env := env) (extra := extra)))
    (capacity : Axis → Nat) : Bool :=
  groups.all (fun anchor ↦ Axis.all.all (fun axis ↦
    decide (load groups axis anchor.reservation.startNs ≤ capacity axis)))

private theorem sum_map_mono {α : Type} (items : List α) (f g : α → Nat)
    (pointwise : ∀ item ∈ items, f item ≤ g item) :
    (items.map f).sum ≤ (items.map g).sum := by
  induction items with
  | nil => simp
  | cons item items ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (pointwise item (by simp))
        (ih (fun other member ↦ pointwise other (by simp [member])))

/-- Sampling starts bounds every nanosecond, without enumerating the time horizon. -/
theorem fits_sound {groups : List (Group (timing := timing) (env := env) (extra := extra))}
    {capacity : Axis → Nat} (accepted : fits groups capacity = true) (axis : Axis) (time : Nat) :
    load groups axis time ≤ capacity axis := by
  classical
  let active := groups.toFinset.filter (fun group ↦
    group.reservation.startNs ≤ time ∧ time < group.reservation.finishNs)
  by_cases nonempty : active.Nonempty
  · obtain ⟨ anchor, member, latest⟩ :=
      Finset.exists_max_image active (fun group ↦ group.reservation.startNs) nonempty
    have anchorIn := Finset.mem_filter.mp member
    have clock := anchorIn.2.1
    have pointwise : ∀ group ∈ groups,
        group.reservation.load axis time ≤
          group.reservation.load axis anchor.reservation.startNs := by
      intro group groupIn
      unfold Reservation.load
      split
      · rename_i covered
        have groupActive : group ∈ active := Finset.mem_filter.mpr
          ⟨ List.mem_toFinset.mpr groupIn, covered⟩
        have startBound := latest group groupActive
        rw [ite_eq_left (by omega)]
      · exact Nat.zero_le _
    have atAnchor : load groups axis anchor.reservation.startNs ≤ capacity axis :=
      of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp accepted anchor (List.mem_toFinset.mp anchorIn.1)) axis axis.mem_all)
    exact (sum_map_mono groups _ _ pointwise).trans atAnchor
  · have zero : load groups axis time = 0 := by
      apply List.sum_eq_zero
      intro value member
      obtain ⟨ group, groupIn, rfl⟩ := List.mem_map.mp member
      unfold Reservation.load
      split
      · rename_i covered
        exact False.elim (nonempty ⟨ group, Finset.mem_filter.mpr
          ⟨ List.mem_toFinset.mpr groupIn, covered⟩⟩)
      · rfl
    rw [zero]
    exact Nat.zero_le _

def parentFits (groups : List (Group (timing := timing) (env := env) (extra := extra)))
    (parent : Reservation) : Bool :=
  decide (parent.startNs ≤ parent.finishNs) &&
  groups.all (fun group ↦ decide (parent.startNs ≤ group.reservation.startNs ∧
    group.reservation.finishNs ≤ parent.finishNs)) && fits groups parent.profile.capacity

theorem parentFits_sound {groups : List (Group (timing := timing) (env := env) (extra := extra))}
    {parent : Reservation} (accepted : parentFits groups parent = true) :
    parent.startNs ≤ parent.finishNs ∧
    (∀ group ∈ groups, parent.startNs ≤ group.reservation.startNs ∧
      group.reservation.finishNs ≤ parent.finishNs) ∧
    (∀ axis time, load groups axis time ≤ parent.load axis time) := by
  simp only [parentFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  refine ⟨ accepted.1.1, accepted.1.2, ?_⟩
  intro axis time
  unfold Reservation.load
  split
  · exact fits_sound accepted.2 axis time
  · rename_i outside
    have zero : load groups axis time = 0 := by
      apply List.sum_eq_zero
      intro value member
      obtain ⟨ group, groupIn, rfl⟩ := List.mem_map.mp member
      have bounds := accepted.1.2 group groupIn
      unfold Reservation.load
      split <;> omega
    omega

/-- Compose using the canonical child-reservation theorem, preserving the exact child operations. -/
def composed (groups : List (Group (timing := timing) (env := env) (extra := extra)))
    (parent : Reservation) (accepted : parentFits groups parent = true) :
    Group (timing := timing) (env := env) (extra := extra) :=
  let proof := parentFits_sound accepted
  composeWithin groups parent proof.1 proof.2.1 proof.2.2

#verify_clean fits_sound
#verify_clean parentFits_sound
#verify_clean composed
end FormalRV.QParamSpecSys.ReservationAdmission
