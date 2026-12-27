import FormalRV.Compile.Preparation.PreparationDeliveryLayout
import FormalRV.Compile.Register.VirtualLayout

/-!
# Delivery layout completeness for virtual placements

This module proves delivery layout completeness for arbitrary code widths and virtual placements
(`selected_valid`, `checked`). The local obligations identify the exact prepared band and its inventory
blocks; physical wire bounds and distinctness follow from the shared inventory placement invariant
`VirtualLayout.Valid`.
-/

namespace FormalRV.Compile.PreparationLayoutComplete

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open PreparationExecution TranslationValidation AddressedPauliMatrix

theorem selected_valid (code : CodeBlock)
    (layout : VirtualLayout.Valid width code.n place inventory)
    (species : MagicSpecies) (family : String) (band : TargetExecution.Pair)
    (positive : 0 < code.n)
    (present : ∀ block < arity species, (family, band.1 + block) ∈ addresses inventory) :
    (PreparationDeliveryLayout.selected code place species family band).Nodup ∧
      ∀ position ∈ PreparationDeliveryLayout.selected code place species family band,
        position < width := by
  have blockBound (i : Nat) (hi : i < code.n * arity species) :
      i / code.n < arity species := by
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    simpa [Nat.mul_comm] using! hi
  constructor
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj equal
    have hib := List.mem_range.mp hi
    have hjb := List.mem_range.mp hj
    obtain ⟨sameBlock, sameWire⟩ := layout.injective
      _ (present _ (blockBound i hib)) _ (present _ (blockBound j hjb))
      _ (Nat.mod_lt i positive) _ (Nat.mod_lt j positive) equal
    have sameQuot : i / code.n = j / code.n := by
      have h := congrArg Prod.snd sameBlock
      simpa using! h
    have reconstructI := Nat.mod_add_div i code.n
    have reconstructJ := Nat.mod_add_div j code.n
    rw [sameQuot, sameWire] at reconstructI
    omega
  · intro position hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact layout.bounded _ (present _ (blockBound i (List.mem_range.mp hi)))
      _ (Nat.mod_lt i positive)

theorem checked (code : CodeBlock) (layout : VirtualLayout.Valid width code.n place inventory)
    (species : MagicSpecies) (family : String) (band : TargetExecution.Pair)
    (physical : 0 < code.n) (logical : 0 < code.k)
    (extent : band.2 = band.1 + arity species)
    (present : ∀ block < arity species, (family, band.1 + block) ∈ addresses inventory) :
    PreparationDeliveryLayout.check code width place inventory species family band = true := by
  obtain ⟨distinct, bounded⟩ := selected_valid code layout species family band physical present
  simp only [PreparationDeliveryLayout.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  exact ⟨⟨physical, logical, extent, distinct, bounded⟩, present⟩

#verify_clean selected_valid
#verify_clean checked

end FormalRV.Compile.PreparationLayoutComplete
