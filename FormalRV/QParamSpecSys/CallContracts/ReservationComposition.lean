import FormalRV.QParamSpecSys.CallContracts.SymbolicCallContract

/-! Compose lists of mixed child reservations through proved local envelopes.
The envelopes may overlap when their summed service profiles fit the parent. No internal
idle time is reclaimed, and quantum ownership remains the independent CallMemory obligation.
-/
namespace FormalRV.QParamSpecSys.ReservationComposition
open FormalRV.System.SysProg GadgetServices ReservationAdmission
set_option autoImplicit false

variable {timing : SysParams} {globals : Materialize.Bindings}
  {extra : MachineContract.Axis → SysOp → Nat}

abbrev Groups := SourceServices.Groups timing globals extra

theorem load_bound (children : Nat → Groups (timing := timing) (globals := globals)
    (extra := extra)) (envelope : Nat → Reservation)
    (admitted : ∀ i, parentFits (children i) (envelope i) = true)
    (indices : List Nat) (axis : MachineContract.Axis) (time : Nat) :
    load (indices.flatMap children) axis time ≤
      load (indices.map (fun i ↦ composed (children i) (envelope i) (admitted i))) axis time := by
  induction indices with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
      have localBound := (parentFits_sound (admitted i)).2.2 axis time
      simpa only [load, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] using Nat.add_le_add localBound ih

theorem parentFits_flattened
    (children : Nat → Groups (timing := timing) (globals := globals) (extra := extra))
    (envelope : Nat → Reservation)
    (admitted : ∀ i, parentFits (children i) (envelope i) = true)
    (indices : List Nat) (parent : Reservation)
    (outer : parentFits
      (indices.map (fun i ↦ composed (children i) (envelope i) (admitted i))) parent = true) :
    parentFits (indices.flatMap children) parent = true := by
  have outerProof := parentFits_sound outer
  apply SymbolicCallContract.parentFits_of_bound _ parent outerProof.1
  · intro group member
    obtain ⟨i, hi, member⟩ := List.mem_flatMap.mp member
    have inside := (parentFits_sound (admitted i)).2.1 group member
    have outside := outerProof.2.1 _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    exact ⟨outside.1.trans inside.1, inside.2.trans outside.2⟩
  · intro axis time
    have first := load_bound children envelope admitted indices axis time
    have second := outerProof.2.2 axis time
    apply (first.trans second).trans
    unfold Reservation.load
    split <;> omega

#verify_clean load_bound
#verify_clean parentFits_flattened
end FormalRV.QParamSpecSys.ReservationComposition
