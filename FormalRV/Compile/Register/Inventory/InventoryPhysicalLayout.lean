import FormalRV.Compile.Register.Block.BlockRegister
import FormalRV.Compile.Register.LayoutSearch

/-!
# Physical register layout generated from the block inventory

This module generates the full physical register layout from the actual inventory. Every local wire of
every distinct block participates, including identity positions in its logical operators. `selected`
and `ordered` list the placed wires (injective by `selected_injective` and `ordered_injective`, within
the register by `capacity`), `positions` and `generate` build the layout (`generated_wire`), and the
full encoder `full` is an isometry (`full_isometry`) whose image is exactly the vectors fixed by all its
checks (`full_complete`). `blockWires` numbers the wires block by block, as `BlockRegister.wire` does
(`blockWires_apply`).
-/

namespace FormalRV.Compile.InventoryPhysicalLayout

open AddressedPauliMatrix TranslationValidation
open scoped Matrix

theorem placedWires_product (n : Nat) (place : Placement) (inventory : List GroundFactor) :
    placedWires n place inventory =
      ((addresses inventory).product (List.range n)).map (fun p ↦ place p.1 p.2) := by
  simp [placedWires, List.product, List.map_flatMap, List.map_map, Function.comp_def]

def selected (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true)
    (i : Fin (addresses inventory).length × Fin n) : Fin width :=
  ⟨place (addresses inventory)[i.1] i.2.val,
    (layoutValid_local width n place inventory h _ (List.getElem_mem i.1.isLt)).2 _ i.2.isLt⟩

theorem selected_injective (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true) :
    Function.Injective (selected width n place inventory h) := by
  have hn : (placedWires n place inventory).Nodup := by
    have hh := h
    simp only [layoutValid, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1
  rw [placedWires_product] at hn
  have hi := (List.nodup_map_iff_inj_on
    ((addresses_distinct inventory).product List.nodup_range)).mp hn
  intro i j he
  have hij := hi ((addresses inventory)[i.1], i.2.val)
    (List.mem_product.mpr ⟨List.getElem_mem i.1.isLt, List.mem_range.mpr i.2.isLt⟩)
    ((addresses inventory)[j.1], j.2.val)
    (List.mem_product.mpr ⟨List.getElem_mem j.1.isLt, List.mem_range.mpr j.2.isLt⟩)
    (congrArg Fin.val he)
  apply Prod.ext
  · apply Fin.ext
    exact (addresses_distinct inventory).getElem_inj_iff.mp (congrArg Prod.fst hij)
  · exact Fin.ext (congrArg Prod.snd hij)

def blockWires (n count : Nat) : Fin count × Fin n ≃ Fin (n * count) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm count n))

/-- `blockWires` places local wire `slot` of block `i` where the block register does. -/
theorem blockWires_apply (n count : Nat) (i : Fin count) (slot : Fin n) :
    blockWires n count (i, slot) = BlockRegister.wire n count i slot := by
  apply Fin.ext
  simp [blockWires, BlockRegister.wire, finProdFinEquiv_apply_val, Nat.add_comm]

def ordered (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true) :
    Fin (n * (addresses inventory).length) → Fin width :=
  selected width n place inventory h ∘ (blockWires n (addresses inventory).length).symm

theorem ordered_injective (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true) :
    Function.Injective (ordered width n place inventory h) :=
  (selected_injective width n place inventory h).comp (blockWires _ _).symm.injective

theorem capacity (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true) :
    n * (addresses inventory).length ≤ width := by
  simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective _
    (ordered_injective width n place inventory h)

def positions (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true) :
    Fin (n * (addresses inventory).length) →
      Fin (n * (addresses inventory).length + (width - n * (addresses inventory).length)) :=
  finCongr (Nat.add_sub_of_le (capacity width n place inventory h)).symm ∘
    ordered width n place inventory h

def generate (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true) :=
  (LayoutSearch.generate (positions width n place inventory h)).get
    ((LayoutSearch.generate_complete _).mpr
      ((finCongr _).injective.comp (ordered_injective width n place inventory h)))

theorem generated_wire (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true)
    (block : Fin (addresses inventory).length) (slot : Fin n) :
    ((generate width n place inventory h).val
      ((blockWires n (addresses inventory).length (block, slot)).castAdd
        (width - n * (addresses inventory).length))).val =
      place (addresses inventory)[block] slot.val := by
  rw [(generate width n place inventory h).property]
  simp [positions, ordered, selected]

noncomputable def full (width n k : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true)
    (block : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ k))) :
    BlockEncoding.Certificate (Fin (2 ^ width))
      (Fin (2 ^ (k * (addresses inventory).length +
        (width - n * (addresses inventory).length)))) :=
  BlockEncoding.reindex
    (PlacedBlockEncoding.certificate (BlockRegister.certificate block (addresses inventory).length)
      (BlockEncoding.identity (Fin (2 ^ (width - n * (addresses inventory).length))))
      (generate width n place inventory h).val)
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (capacity width n place inventory h)))).symm
    (Equiv.refl _)

theorem full_isometry (width n k : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true)
    (block : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ k))) :
    (full width n k place inventory h block).matrix.conjTranspose *
      (full width n k place inventory h block).matrix = 1 :=
  (full width n k place inventory h block).isometry

theorem full_complete (width n k : Nat) (place : Placement) (inventory : List GroundFactor)
    (h : layoutValid width n place inventory = true)
    (block : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ k)))
    (v : Fin (2 ^ width) → ℂ) :
    (∃ logical, (full width n k place inventory h block).matrix *ᵥ logical = v) ↔
      ∀ S ∈ (full width n k place inventory h block).checks, S *ᵥ v = v :=
  (full width n k place inventory h block).range_iff v

#verify_clean placedWires_product
#verify_clean blockWires_apply
#verify_clean selected_injective
#verify_clean ordered_injective
#verify_clean capacity
#verify_clean generate
#verify_clean generated_wire
#verify_clean full
#verify_clean full_isometry
#verify_clean full_complete

end FormalRV.Compile.InventoryPhysicalLayout
