import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryClock
import FormalRV.QParamSpecSys.Services.IterationResources

/-! Repeated mixed blocks retain all immediate child reservations. A saved parent envelope
bounds their full profiles, including inactive gaps inside opaque callees, on every service axis.
-/
namespace FormalRV.QParamSpecSys.ClosedReservationIterations
open FormalRV.System.SysProg GadgetServices MachineContract
set_option autoImplicit false

theorem nested_load {timing : SysParams} {env : String → Nat} {extra : Axis → SysOp → Nat}
    (indices : List Nat) (children : Nat → List (CertifiedGroup timing env extra))
    (parents : Nat → CertifiedGroup timing env extra) (axis : Axis) (time : Nat)
    (bounded : ∀ i ∈ indices,
      load (children i) axis time ≤ (parents i).reservation.load axis time) :
    load (indices.flatMap children) axis time ≤ load (indices.map parents) axis time := by
  induction indices with
  | nil => simp [load]
  | cons i rest ih =>
    simp only [List.flatMap_cons, load, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    exact Nat.add_le_add (bounded i List.mem_cons_self)
      (ih (fun j member ↦ bounded j (List.mem_cons_of_mem i member)))

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint}

def groups (children : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (period n : Nat) := (List.range n).flatMap
      (fun i ↦ children.map (ClockTranslation.group (i * period)))

theorem load_bound
    (children : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (parent : Reservation) (admitted : ReservationAdmission.parentFits children parent = true)
    (period : Nat) (interval : parent.startNs = 0 ∧ parent.finishNs = period)
    (supply : Supply) (room : ∀ axis, parent.profile.capacity axis ≤ capacity supply axis)
    (n : Nat) (axis : Axis) (time : Nat) :
    load (groups children period n) axis time ≤ capacity supply axis := by
  let aggregate := ReservationAdmission.composed children parent admitted
  let parents := fun i ↦ ClockTranslation.group (i * period) aggregate
  apply (nested_load (List.range n) _ parents axis time ?_).trans
  · apply sequential_load_bound _ (IterationResources.ordered_groups parents n ?_) axis time
      (capacity supply axis)
    · intro item member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact room axis
    · intro i j earlier _
      change parent.finishNs + i * period ≤ parent.startNs + j * period
      rw [interval.1, interval.2, Nat.zero_add]
      simpa only [Nat.succ_mul, Nat.add_comm] using
        Nat.mul_le_mul_right period (Nat.succ_le_of_lt earlier)
  · intro i _
    exact (ReservationAdmission.parentFits_sound (by
      change ReservationAdmission.parentFits
        (children.map (ClockTranslation.group (i * period)))
        (ClockTranslation.reservation (i * period) parent) = true
      rw [GuardedBoundaryClock.parent_fits]
      exact admitted)).2.2 axis time

theorem fits
    (children : List (CertifiedGroup timing env (VerifiedResources.factoryDemand factories)))
    (parent : Reservation) (admitted : ReservationAdmission.parentFits children parent = true)
    (period : Nat) (interval : parent.startNs = 0 ∧ parent.finishNs = period)
    (supply : Supply) (room : ∀ axis, parent.profile.capacity axis ≤ capacity supply axis)
    (n : Nat) : ReservationAdmission.fits (groups children period n) (capacity supply) = true := by
  apply List.all_eq_true.mpr
  intro anchor _
  apply List.all_eq_true.mpr
  intro axis _
  exact decide_eq_true (load_bound children parent admitted period interval supply room n axis
    anchor.reservation.startNs)

#verify_clean nested_load
#verify_clean load_bound
#verify_clean fits

end FormalRV.QParamSpecSys.ClosedReservationIterations
