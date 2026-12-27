import FormalRV.Compile.Register.EmittedSignedDelivery
import FormalRV.Compile.Register.Block.BlockFamilyPermutation

/-!
# Resource block selection from the emitted band

This module selects and orders the resource blocks from the actual emitted band within the complete
inventory. Under a passing `check`, `block` locates each resource block (`block_exact`,
`block_injective`, `capacity`), `selected` lists them and `permutation` is the generated block
permutation used to regroup the signed full encoder (`selected_block`).
-/

namespace FormalRV.Compile.InventoryResourceSelection

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open PreparationExecution PreparationDeliveryLayout AddressedPauliMatrix
open TranslationValidation (GroundFactor)

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}

theorem declared (h : check code width place inventory species family band = true)
    (i : Fin (arity species)) : (family, band.1 + i.val) ∈ addresses inventory := by
  have hh := h
  simp only [check, Bool.and_eq_true] at hh
  exact of_decide_eq_true (List.all_eq_true.mp hh.2 i.val (List.mem_range.mpr i.isLt))

def block (h : check code width place inventory species family band = true)
    (i : Fin (arity species)) : Fin (addresses inventory).length :=
  ⟨(addresses inventory).idxOf (family, band.1 + i.val),
    List.idxOf_lt_length_of_mem (declared h i)⟩

theorem block_exact (h : check code width place inventory species family band = true)
    (i : Fin (arity species)) : (addresses inventory)[block h i] = (family, band.1 + i.val) :=
  List.getElem_idxOf _

theorem block_injective (h : check code width place inventory species family band = true) :
    Function.Injective (block h) := by
  intro i j he
  have ha := congrArg (fun k : Fin (addresses inventory).length ↦ (addresses inventory)[k]) he
  dsimp only at ha
  rw [block_exact, block_exact] at ha
  exact Fin.ext (Nat.add_left_cancel (congrArg Prod.snd ha))

theorem capacity (h : check code width place inventory species family band = true) :
    arity species ≤ (addresses inventory).length := by
  simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective _ (block_injective h)

def selected (h : check code width place inventory species family band = true) :
    Fin (arity species) → Fin (arity species + ((addresses inventory).length - arity species)) :=
  (finCongr (Nat.add_sub_of_le (capacity h))).symm ∘ block h

def permutation (h : check code width place inventory species family band = true) :=
  (LogicalSubsystem.generate (selected h)).get
    ((LogicalSubsystem.generate_complete _).mpr
      ((finCongr _).symm.injective.comp (block_injective h)))

theorem selected_block (h : check code width place inventory species family band = true)
    (i : Fin (arity species)) :
    ((permutation h).permutation
      (i.castAdd ((addresses inventory).length - arity species))).val = (block h i).val := by
  rw [(permutation h).placed]
  rfl

#verify_clean declared
#verify_clean block_exact
#verify_clean block_injective
#verify_clean capacity
#verify_clean permutation
#verify_clean selected_block

end FormalRV.Compile.InventoryResourceSelection
