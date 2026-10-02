import FormalRV.Examples.GE2021PreparationShared.RetainedInput

/-! All six authored service reservations for the returning preparation.
The saved nested-call reservations are retained, including their idle intervals;
unused factory capacity is proved to be zero rather than reserved unnecessarily. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedServices
open FormalRV.System.SysProg QParamSpecSys EncoderInput RetainedPreparation
open MachineContract GadgetServices
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem groups_partition : (WholeSource.block [] (by rfl)).groups =
    (block [] (by rfl)).groups ++ (FinalRelease.block []).groups := by
  change _ ++ (_ ++ (_ ++ _)) = (_ ++ (_ ++ _)) ++ _
  simp only [List.append_assoc]

theorem within (group : WholeServices.Group) (member : group ∈ (block [] (by rfl)).groups) :
    group ∈ (WholeSource.block [] (by rfl)).groups := by
  rw [groups_partition]
  exact List.mem_append_left _ member

theorem bound (axis : Axis) (time : Nat) :
    load (block [] (by rfl)).groups axis time ≤ capacity Input.supply axis := by
  have whole := WholeServices.reserved Input.supply (fun _ ↦ Nat.le_refl _) axis time
  rw [groups_partition] at whole
  simp only [load, List.map_append, List.sum_append] at whole ⊢
  omega

theorem primitive_zero (op : SysOp) (member : op ∈ WholeSource.operations) :
    weight Input.timing env .factories op (VerifiedResources.factoryDemand []) = 0 := by
  have checked := List.all_eq_true.mp WholeStatic.checked op member
  simp only [WholeStatic.check, CallerStatic.check, Bool.and_eq_true] at checked
  have supported := checked.1.1.1
  have factory := checked.1.1.2
  cases kind : op.kind <;>
    simp [weight, wMagicAt, wMagic, VerifiedResources.factoryDemand, kind]
  all_goals simp [VerifiedResources.supported, VerifiedResources.factoryFits,
    VerifiedResources.factoryFor, kind] at supported factory

theorem group_zero (group : WholeServices.Group) (member : group ∈ (block [] (by rfl)).groups) :
    group.reservation.profile.capacity .factories = 0 := by
  have original := within group member
  change group ∈ (WholeSource.allocationBlock []).groups ++
    (PrimitiveServiceGroups.groups _ _ _ (operations.map (Materialize.instantiateOp [] 0)) ++ _)
    at member
  rw [WholeSource.normalized] at member
  rcases List.mem_append.mp member with allocation | later
  · obtain ⟨op, _, rfl⟩ := List.mem_map.mp allocation
    apply primitive_zero
    rw [← WholeSource.exact_ops [] (by rfl)]
    exact List.mem_flatMap.mpr ⟨_, original, List.mem_singleton_self _⟩
  rcases List.mem_append.mp later with encoder | maintenance
  · obtain ⟨op, _, rfl⟩ := List.mem_map.mp encoder
    apply primitive_zero
    rw [← WholeSource.exact_ops [] (by rfl)]
    exact List.mem_flatMap.mpr ⟨_, original, List.mem_singleton_self _⟩
  · rw [PreparationAdmission.exact_groups] at maintenance
    obtain ⟨batch, legal, inside⟩ := List.mem_flatMap.mp maintenance
    rcases List.mem_append.mp inside with round | decode
    · obtain ⟨index, _, rfl⟩ := List.mem_map.mp round
      rfl
    · have same := List.mem_singleton.mp decode
      subst group
      exact (PrimitiveServiceGroups.profile_capacity _ _ _ _ .factories).trans
        (PreparationServices.decoder_weight [] batch (List.mem_range.mp legal) .factories)

def parent : Reservation := ⟨0, 11396320, PlacementContract.profile⟩

theorem profile_bound (axis : Axis) (time : Nat) :
    load (block [] (by rfl)).groups axis time ≤ parent.profile.capacity axis := by
  cases axis with
  | factories =>
    change load (block [] (by rfl)).groups .factories time ≤ 0
    apply Nat.le_of_eq
    apply List.sum_eq_zero
    intro amount member
    obtain ⟨group, present, rfl⟩ := List.mem_map.mp member
    simp only [Reservation.load, group_zero group present, ite_self]
  | gates => exact bound .gates time
  | decoders => exact bound .decoders time
  | classical => exact bound .classical time
  | routing => exact bound .routing time
  | ancilla => exact bound .ancilla time

theorem admitted : ReservationAdmission.parentFits (block [] (by rfl)).groups parent = true :=
  SymbolicCallContract.parentFits_of_bound _ parent (by decide)
    (by intro group member; exact ⟨Nat.zero_le _, WholeWitness.ends group (within group member)⟩)
    profile_bound

theorem named : GadgetServiceSpec.readProfile RetainedInput.fields "prepareYReturn" =
    some parent.profile := by rfl

#verify_clean groups_partition
#verify_clean bound
#verify_clean primitive_zero
#verify_clean group_zero
#verify_clean profile_bound
#verify_clean admitted
#verify_clean named
end FormalRV.Examples.GE2021PreparationShared.RetainedServices
