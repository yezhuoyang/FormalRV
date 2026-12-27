import FormalRV.Compile.Register.Inventory.InventoryDeliveryModel
import FormalRV.Compile.FileCertificate.DynamicFileStructure

/-!
# Codespace, positivity and branch mass of the inventory service

This module proves codespace preservation, positivity and total branch mass for the generated inventory
service (`leaf`) and the actual guarded target interpreter (`preserves`, `positive`, `mass`). Skipped guards
preserve their input branch exactly (`guarded`).
-/

namespace FormalRV.Compile.InventoryExecutionProperties

open AddressedPauliMatrix TranslationValidation PreparationExecution
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.PauliRotation (projHalf)
open scoped ComplexOrder

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code)

noncomputable def leaf := TargetExecution.densityLeaf (AddressedExecution.model width place)
  code (InventoryDeliveryModel.delivery layout block)

theorem preserves (action : TargetExecution.Action)
    (checked : DynamicFileStructure.checkAction code width place inventory action = true)
    (state : TargetExecution.State (Density width))
    (valid : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    ∀ next ∈ leaf layout block action state,
      AddressedExecution.GlobalSpace code width place inventory next.quantum := by
  cases action with
  | measurement env protocol | frame factors | conditional pair factors | rotation request =>
    exact AddressedExecution.checked_densityLeaf_preserves code width place inventory _ _
      state checked valid
  | preparation species family band =>
    intro next hn
    simp only [leaf, TargetExecution.densityLeaf,
      InventoryDeliveryModel.checked layout block checked, List.mem_singleton] at hn
    subst next
    exact InventorySignedDelivery.globalSpace checked layout block state.quantum valid

theorem positive (action : TargetExecution.Action)
    (checked : DynamicFileStructure.checkAction code width place inventory action = true)
    (state : TargetExecution.State (Density width))
    (valid : AddressedExecution.GlobalSpace code width place inventory state.quantum)
    (positive : state.quantum.PosSemidef) :
    ∀ next ∈ leaf layout block action state, next.quantum.PosSemidef := by
  cases action with
  | measurement env protocol =>
    rw [leaf, AddressedExecution.checked_measurement_leaf code width place inventory
      env protocol _ state checked valid]
    intro next hn
    obtain ⟨outcome, _, rfl⟩ := List.mem_map.mp hn
    have hh :
        (protocol.plan (AddressedExecution.model width place) code env).observable.conjTranspose =
          (protocol.plan (AddressedExecution.model width place) code env).observable :=
      (AddressedExecution.checked_action_laws code width place inventory _ checked).1
    have hp := positive.mul_mul_conjTranspose_same
      (projHalf (protocol.plan (AddressedExecution.model width place) code env).observable outcome)
    rwa [FormalRV.PauliRotation.projHalf_hermitian _ hh outcome] at hp
  | rotation request | frame factors =>
    intro next hn
    simp only [leaf, TargetExecution.densityLeaf, List.mem_singleton] at hn
    subst next
    exact positive.mul_mul_conjTranspose_same _
  | conditional pair factors =>
    intro next hn
    simp only [leaf, TargetExecution.densityLeaf, List.mem_singleton] at hn
    subst next
    change (if state.outcomes pair then _ else state.quantum).PosSemidef
    split
    · exact positive.mul_mul_conjTranspose_same _
    · exact positive
  | preparation species family band =>
    exact InventoryDeliveryModel.positive layout block species family band state positive

theorem mass (action : TargetExecution.Action)
    (checked : DynamicFileStructure.checkAction code width place inventory action = true)
    (state : TargetExecution.State (Density width))
    (valid : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    PreparationMass.mass (leaf layout block action state) = Matrix.trace state.quantum := by
  cases action with
  | measurement env protocol =>
    rw [leaf, AddressedExecution.checked_measurement_leaf code width place inventory
      env protocol _ state checked valid]
    change Matrix.trace (projHalf _ false * state.quantum * projHalf _ false) +
      (Matrix.trace (projHalf _ true * state.quantum * projHalf _ true) + 0) = _
    rw [add_zero]
    exact PreparationMass.projective_trace _ _
      (AddressedExecution.checked_action_laws code width place inventory _ checked).2.1
  | frame factors =>
    obtain ⟨hh, hi, _⟩ :=
      AddressedExecution.checked_action_laws code width place inventory factors checked
    simpa only [leaf, TargetExecution.densityLeaf, PreparationMass.mass, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] using!
        PreparationMass.frame_trace _ state.quantum hh hi
  | conditional pair factors =>
    obtain ⟨hh, hi, _⟩ :=
      AddressedExecution.checked_action_laws code width place inventory factors checked
    simp only [leaf, TargetExecution.densityLeaf, PreparationMass.mass, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split
    · exact PreparationMass.frame_trace _ state.quantum hh hi
    · rfl
  | rotation request =>
    obtain ⟨hh, hi, _⟩ := AddressedExecution.checked_action_laws code width place inventory
      request.factors checked
    simpa only [leaf, TargetExecution.densityLeaf, PreparationMass.mass, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] using!
        RotationPrimitive.trace _ state.quantum hh hi
          (RotationPrimitive.angle request.negative request.exponent)
  | preparation species family band =>
    simpa only [leaf, TargetExecution.densityLeaf,
      InventoryDeliveryModel.checked layout block checked, PreparationMass.mass, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] using!
        InventorySignedDelivery.trace checked layout block state.quantum

theorem guarded (tree : GuardedTargetExecution.Action)
    (checked : (GuardedTargetExecution.atoms tree).all
      (DynamicFileStructure.checkAction code width place inventory) = true)
    (state : TargetExecution.State (Density width))
    (valid : AddressedExecution.GlobalSpace code width place inventory state.quantum)
    (pos : state.quantum.PosSemidef) :
    (∀ next ∈ GuardedTargetExecution.run (leaf layout block) tree state,
      AddressedExecution.GlobalSpace code width place inventory next.quantum ∧
        next.quantum.PosSemidef) ∧
    PreparationMass.mass (GuardedTargetExecution.run (leaf layout block) tree state) =
      Matrix.trace state.quantum := by
  induction tree generalizing state with
  | skip =>
    exact ⟨fun next hn ↦ by simpa only [List.mem_singleton.mp hn] using! And.intro valid pos,
      by simp [GuardedTargetExecution.run, PreparationMass.mass]⟩
  | atom action =>
    have hc : DynamicFileStructure.checkAction code width place inventory action = true := by
      simpa [GuardedTargetExecution.atoms] using! checked
    exact ⟨fun next hn ↦ ⟨preserves layout block action hc state valid next hn,
      positive layout block action hc state valid pos next hn⟩,
      mass layout block action hc state valid⟩
  | seq first second ihf ihs =>
    simp only [GuardedTargetExecution.atoms, List.all_append, Bool.and_eq_true] at checked
    have firstLaw := ihf checked.1 state valid pos
    constructor
    · intro next hn
      obtain ⟨middle, hm, hn⟩ := List.mem_flatMap.mp hn
      exact (ihs checked.2 middle (firstLaw.1 middle hm).1 (firstLaw.1 middle hm).2).1 next hn
    · change PreparationMass.mass
        (List.flatMap (GuardedTargetExecution.run (leaf layout block) second)
          (GuardedTargetExecution.run (leaf layout block) first state)) = _
      rw [PreparationMass.mass_flatMap _ _ (fun middle hm ↦
        (ihs checked.2 middle (firstLaw.1 middle hm).1 (firstLaw.1 middle hm).2).2)]
      exact firstLaw.2
  | guard selectors body ih =>
    simp only [GuardedTargetExecution.run]
    split
    · exact ih checked state valid pos
    · exact ⟨fun next hn ↦ by simpa only [List.mem_singleton.mp hn] using! And.intro valid pos,
        by simp [PreparationMass.mass]⟩

#verify_clean guarded
#verify_clean preserves
#verify_clean positive
#verify_clean mass

end FormalRV.Compile.InventoryExecutionProperties
