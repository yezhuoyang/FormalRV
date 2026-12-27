import FormalRV.Compile.Register.Inventory.InventoryPhysicalLayout
import FormalRV.Compile.Register.Block.BlockFamilyPermutation
import FormalRV.Compile.Register.Logical.LogicalSubsystem

/-! Coordinates for the actual full inventory encoder. Both charts are generated from its
checked placement, and retain every ambient spectator bit. -/
namespace FormalRV.Compile.InventoryBlockChart

open AddressedPauliMatrix TranslationValidation BlockEncoding SystemTensorEmbedding
open scoped Matrix Kronecker

variable (width n k : Nat) (place : Placement) (inventory : List GroundFactor)
  (h : layoutValid width n place inventory = true)

def physical :
    Space (Fin (2 ^ n)) (addresses inventory).length ×
        Fin (2 ^ (width - n * (addresses inventory).length)) ≃ Fin (2 ^ width) :=
  (Equiv.prodCongr (BlockRegister.index n (addresses inventory).length) (Equiv.refl _)).trans
    ((PlacedBlockEncoding.physicalIndex (n * (addresses inventory).length)
      (width - n * (addresses inventory).length)
      (InventoryPhysicalLayout.generate width n place inventory h).val).trans
        (finCongr (congrArg (2 ^ ·)
          (Nat.add_sub_of_le (InventoryPhysicalLayout.capacity width n place inventory h)))))

def logical :
    Space (Fin (2 ^ k)) (addresses inventory).length ×
        Fin (2 ^ (width - n * (addresses inventory).length)) ≃
      Fin (2 ^ (k * (addresses inventory).length +
        (width - n * (addresses inventory).length))) :=
  (Equiv.prodCongr (BlockRegister.index k (addresses inventory).length) (Equiv.refl _)).trans
    (paddingIndex (k * (addresses inventory).length)
      (width - n * (addresses inventory).length))

theorem matrix (block : Certificate (Fin (2 ^ n)) (Fin (2 ^ k))) :
    (InventoryPhysicalLayout.full width n k place inventory h block).matrix.submatrix
        (physical width n place inventory h) (logical width n k inventory) =
      (repeated block (addresses inventory).length).matrix ⊗ₖ
        (1 : Matrix (Fin (2 ^ (width - n * (addresses inventory).length))) _ ℂ) := by
  ext p l
  simp [InventoryPhysicalLayout.full, PlacedBlockEncoding.certificate,
    BlockRegister.certificate, BlockEncoding.reindex, pair, identity, physical, logical]
  exact Or.inl rfl

theorem cast_bit {a b : Nat} (hab : a = b) (state : Fin (2 ^ a)) (i : Fin a) :
    finFunctionFinEquiv.symm (finCongr (congrArg (2 ^ ·) hab) state) (finCongr hab i) =
      finFunctionFinEquiv.symm state i := by
  subst b
  rfl

theorem selected_bit
    (state : Space (Fin (2 ^ n)) (addresses inventory).length)
    (extra : Fin (2 ^ (width - n * (addresses inventory).length)))
    (i : Fin (n * (addresses inventory).length)) :
    finFunctionFinEquiv.symm (physical width n place inventory h (state, extra))
        (InventoryPhysicalLayout.ordered width n place inventory h i) =
      finFunctionFinEquiv.symm (BlockRegister.index n (addresses inventory).length state) i := by
  let c : LogicalSubsystem.Certificate (InventoryPhysicalLayout.positions
      width n place inventory h) :=
    ⟨(InventoryPhysicalLayout.generate width n place inventory h).val,
      (InventoryPhysicalLayout.generate width n place inventory h).property⟩
  have he := c.bit extra (BlockRegister.index n (addresses inventory).length state) i
  have hd := Nat.add_sub_of_le (InventoryPhysicalLayout.capacity width n place inventory h)
  have hw : InventoryPhysicalLayout.ordered width n place inventory h i =
      finCongr hd (InventoryPhysicalLayout.positions width n place inventory h i) := by
    simp [InventoryPhysicalLayout.positions]
  rw [hw]
  change finFunctionFinEquiv.symm (finCongr (congrArg (2 ^ ·) hd)
    (c.split (extra, BlockRegister.index n (addresses inventory).length state))) _ = _
  rw [cast_bit]
  exact he

theorem block_bit
    (state : Space (Fin (2 ^ n)) (addresses inventory).length)
    (extra : Fin (2 ^ (width - n * (addresses inventory).length)))
    (b : Fin (addresses inventory).length) (slot : Fin n) :
    finFunctionFinEquiv.symm (physical width n place inventory h (state, extra))
        (InventoryPhysicalLayout.selected width n place inventory h (b, slot)) =
      finFunctionFinEquiv.symm (BlockRegister.blockAt state b) slot := by
  have hw : BlockRegister.wire n (addresses inventory).length b slot =
      InventoryPhysicalLayout.blockWires n (addresses inventory).length (b, slot) := by
    apply Fin.ext
    simp [BlockRegister.wire, InventoryPhysicalLayout.blockWires,
      finProdFinEquiv_apply_val, Nat.add_comm]
  have he := selected_bit width n place inventory h state extra
    (BlockRegister.wire n (addresses inventory).length b slot)
  rw [BlockRegister.index_bit] at he
  simpa only [hw, InventoryPhysicalLayout.ordered, Function.comp_apply,
    Equiv.symm_apply_apply] using! he

#verify_clean physical
#verify_clean logical
#verify_clean matrix
#verify_clean cast_bit
#verify_clean selected_bit
#verify_clean block_bit

end FormalRV.Compile.InventoryBlockChart
