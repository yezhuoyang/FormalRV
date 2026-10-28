import FormalRV.Compile.Register.Inventory.InventoryBlockChart
import FormalRV.Compile.Register.Inventory.InventoryResourceSelection
import FormalRV.Compile.Register.Encoded.EncodedBlockReset

/-!
# Emitted resource band isolated inside the full inventory encoder

This module isolates the emitted resource band inside the generated full inventory encoder. The
physical and logical charts (`physical`, `logical`, `physicalPartition`, `logicalPartition`, built from
`regroup` and `rotate`) use the same generated block permutation, including its complete spectator
complement; no factorization equation is requested from the caller. `matrix` and `matrix_partition`
factor the encoder along this partition, with `rest` the encoder of the remaining blocks, and `reset`
states the resource reset law.
-/

namespace FormalRV.Compile.InventoryResourceChart

open AddressedPauliMatrix TranslationValidation BlockEncoding
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax PreparationExecution
open scoped Matrix Kronecker

def regroup (P : Type) (total active : Nat) (h : active ≤ total)
    (σ : Equiv.Perm (Fin (active + (total - active)))) :
    Space P active × Space P (total - active) ≃ Space P total :=
  (BlockFamilyPermutation.isolate P active (total - active) σ).trans
    (Equiv.cast (congrArg (Space P) (Nat.add_sub_of_le h)))

theorem repeated_cast {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    (block : Certificate P L) {a b : Nat} (h : a = b) :
    (repeated block b).matrix.submatrix (Equiv.cast (congrArg (Space P) h))
        (Equiv.cast (congrArg (Space L) h)) = (repeated block a).matrix := by
  subst b
  rfl

theorem matrix_regroup {P L : Type} [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L] (block : Certificate P L)
    (total active : Nat) (h : active ≤ total)
    (σ : Equiv.Perm (Fin (active + (total - active)))) :
    (repeated block total).matrix.submatrix (regroup P total active h σ)
        (regroup L total active h σ) =
      (repeated block active).matrix ⊗ₖ (repeated block (total - active)).matrix := by
  change ((repeated block total).matrix.submatrix
    (Equiv.cast (congrArg (Space P) (Nat.add_sub_of_le h)))
    (Equiv.cast (congrArg (Space L) (Nat.add_sub_of_le h)))).submatrix
      (BlockFamilyPermutation.isolate P active (total - active) σ)
      (BlockFamilyPermutation.isolate L active (total - active) σ) = _
  rw [repeated_cast block (Nat.add_sub_of_le h), BlockFamilyPermutation.matrix_isolate]

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)

def blocks (w : Nat) :=
  regroup (Fin (2 ^ w)) (addresses inventory).length (arity species)
    (InventoryResourceSelection.capacity delivery)
    (InventoryResourceSelection.permutation delivery).permutation

def physical (layout : layoutValid width code.n place inventory = true) :=
  (Equiv.prodCongr (blocks delivery code.n) (Equiv.refl _)).trans
    (InventoryBlockChart.physical width code.n place inventory layout)

def logical :=
  (Equiv.prodCongr (blocks delivery code.k) (Equiv.refl _)).trans
    (InventoryBlockChart.logical width code.n code.k inventory)

theorem matrix (layout : layoutValid width code.n place inventory = true)
    (block : Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k))) :
    (InventoryPhysicalLayout.full width code.n code.k place inventory layout block).matrix.submatrix
        (physical delivery layout) (logical delivery) =
      ((repeated block (arity species)).matrix ⊗ₖ
        (repeated block ((addresses inventory).length - arity species)).matrix) ⊗ₖ
          (1 : Matrix (Fin (2 ^ (width - code.n * (addresses inventory).length))) _ ℂ) := by
  change (Matrix.submatrix
    (InventoryPhysicalLayout.full width code.n code.k place inventory layout block).matrix
      (InventoryBlockChart.physical width code.n place inventory layout)
      (InventoryBlockChart.logical width code.n code.k inventory)).submatrix
        (Equiv.prodCongr (blocks delivery code.n) (Equiv.refl _))
        (Equiv.prodCongr (blocks delivery code.k) (Equiv.refl _)) = _
  rw [InventoryBlockChart.matrix]
  ext p l
  have he := congrFun (congrFun (matrix_regroup block _ _
    (InventoryResourceSelection.capacity delivery)
    (InventoryResourceSelection.permutation delivery).permutation) p.1) l.1
  exact congrArg (fun v : ℂ ↦ v *
    (1 : Matrix (Fin (2 ^ (width - code.n * (addresses inventory).length))) _ ℂ) p.2 l.2) he

def rotate (A B C : Type) : ((B × C) × A) ≃ ((A × B) × C) where
  toFun := fun p ↦ ((p.2, p.1.1), p.1.2)
  invFun := fun p ↦ ((p.1.2, p.2), p.1.1)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

def physicalPartition (layout : layoutValid width code.n place inventory = true) :=
  ((rotate _ _ _).trans (physical delivery layout)).symm

def logicalPartition := ((rotate _ _ _).trans (logical delivery)).symm

noncomputable def rest (block : Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k))) :=
  pair (repeated block ((addresses inventory).length - arity species))
    (identity (Fin (2 ^ (width - code.n * (addresses inventory).length))))

theorem matrix_partition (layout : layoutValid width code.n place inventory = true)
    (block : Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k))) :
    (InventoryPhysicalLayout.full width code.n code.k place inventory layout block).matrix =
      ((rest (inventory := inventory) (width := width) (species := species) block).matrix ⊗ₖ
        (repeated block (arity species)).matrix).submatrix
          (physicalPartition delivery layout) (logicalPartition delivery) := by
  have he := congrArg (fun M ↦ M.submatrix
    (physical delivery layout).symm (logical delivery).symm) (matrix delivery layout block)
  simp only [Matrix.submatrix_submatrix, Function.comp_def,
    Equiv.apply_symm_apply] at he
  refine he.trans ?_
  ext p l
  simp only [physicalPartition, logicalPartition, Matrix.submatrix_submatrix,
    Function.comp_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    rotate, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, rest, pair, identity]
  ring

theorem reset (layout : layoutValid width code.n place inventory = true)
    (block : Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k)))
    (ψ : Space (Fin (2 ^ code.k)) (arity species) → ℂ)
    (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length))) :
    EncodedBlockReset.resetAlong (physicalPartition delivery layout)
        ((repeated block (arity species)).matrix *ᵥ ψ)
        (EncodingIsometry.encodeDensity
          (InventoryPhysicalLayout.full width code.n code.k place inventory layout block).matrix
          ρ) =
      EncodingIsometry.encodeDensity
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout block).matrix
        (EncodedBlockReset.resetAlong (logicalPartition delivery) ψ ρ) := by
  rw [matrix_partition delivery layout block]
  exact EncodedBlockReset.reset_transport _ _ (repeated block (arity species)).isometry ψ _ _ ρ

#verify_clean repeated_cast
#verify_clean matrix_regroup
#verify_clean blocks
#verify_clean physical
#verify_clean logical
#verify_clean matrix
#verify_clean matrix_partition
#verify_clean reset

end FormalRV.Compile.InventoryResourceChart
