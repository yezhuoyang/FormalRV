import FormalRV.Compile.Register.Inventory.InventoryRegisterActions
import FormalRV.Compile.Register.Block.BlockRegisterChecks

/-!
# Inventory encoder checks matched to the addressed interpreter

This module relates the generated encoder's internal checks to the actual addressed interpreter checks.
It defines the placed check operator `placedOperator` and proves `full_check_exists`, `placed_signed`
and `checks_declared`. The connection gives `reconstruct`, which allows reconstruction and decoding on
the interpreter's reachable codespace.
-/

namespace FormalRV.Compile.InventoryRegisterChecks

open AddressedPauliMatrix TranslationValidation SignedPauliMatrix
open BlockRegister SystemTensorEmbedding SystemTensorPermutation
open scoped Kronecker

noncomputable def placedOperator (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width n place inventory = true)
    (A : Density (n * (addresses inventory).length)) : Density width :=
  (Matrix.reindex
    (basisPerm (InventoryPhysicalLayout.generate width n place inventory layout).val)
    (basisPerm (InventoryPhysicalLayout.generate width n place inventory layout).val)
    (embed (n * (addresses inventory).length)
      (width - n * (addresses inventory).length) A)).submatrix
      (finCongr (congrArg (2 ^ ·)
        (Nat.add_sub_of_le (InventoryPhysicalLayout.capacity width n place inventory layout)))).symm
      (finCongr (congrArg (2 ^ ·)
        (Nat.add_sub_of_le (InventoryPhysicalLayout.capacity width n place inventory layout)))).symm

theorem full_check_exists (width n k : Nat) (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width n place inventory = true)
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ k))) (S : Density width)
    (h : S ∈ (InventoryPhysicalLayout.full width n k place inventory layout c).checks) :
    ∃ A ∈ (BlockRegister.certificate c (addresses inventory).length).checks,
      S = placedOperator width n place inventory layout A := by
  simp only [InventoryPhysicalLayout.full, PlacedBlockEncoding.certificate, BlockEncoding.reindex,
    BlockEncoding.pair, BlockEncoding.identity, List.map_nil, List.append_nil,
    List.map_map, List.mem_map] at h
  obtain ⟨A, hA, rfl⟩ := h
  refine ⟨A, hA, ?_⟩
  simp only [placedOperator, embed, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_submatrix, PlacedBlockEncoding.physicalIndex,
    Function.comp_def]
  rfl

theorem placed_signed (width n : Nat) (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width n place inventory = true)
    (block : Fin (addresses inventory).length) (p : FormalRV.Framework.PauliSem.PauliString) :
    placedOperator width n place inventory layout
        (BlockRegister.onPort (signedMatrix n p) (addresses inventory).length block) =
      signedMatrix width (ambient width n (place (addresses inventory)[block]) p) := by
  let count := (addresses inventory).length
  let extra := width - n * count
  let σ := (InventoryPhysicalLayout.generate width n place inventory layout).val
  have matching (i : Fin n) : place (addresses inventory)[block] i.val =
      (σ ((wire n count block i).castAdd extra)).val := by
    have hw : wire n count block i = InventoryPhysicalLayout.blockWires n count (block, i) := by
      apply Fin.ext
      simp [wire, InventoryPhysicalLayout.blockWires, finProdFinEquiv_apply_val, Nat.add_comm]
    rw [hw]
    exact (InventoryPhysicalLayout.generated_wire width n place inventory layout block i).symm
  have hm := AddressedTensorTransport.addressed_matrix (n * count) extra n
    (fun i ↦ n * block.val + i) (place (addresses inventory)[block])
    (fun i hi ↦ (wire n count block ⟨i, hi⟩).isLt)
    (fun _ _ _ _ he ↦ Nat.add_left_cancel he) σ matching p
  unfold placedOperator
  rw [BlockRegisterOperators.onPort_signed, hm]
  exact AddressedTensorTransport.signed_cast
    (Nat.add_sub_of_le (InventoryPhysicalLayout.capacity width n place inventory layout)) _ _ _

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem checks_declared (c : CertifiedCodeBlock.Certificate code) (width : Nat)
    (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width code.n place inventory = true) :
    ∀ S ∈ (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).checks,
      S ∈ AddressedExecution.checks code width place inventory := by
  intro S hS
  obtain ⟨A, hA, rfl⟩ := full_check_exists width code.n code.k place inventory layout c.block S hS
  obtain ⟨block, localCheck, hc, rfl⟩ := BlockRegisterChecks.flat_check_exists _ _ _ hA
  change localCheck ∈ code.stabs.map (fun op ↦ signedMatrix code.n
    (CodeInterpretation.denseOper code.n op)) at hc
  obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hc
  rw [placed_signed]
  apply List.mem_map.mpr
  refine ⟨_, ?_, rfl⟩
  exact List.mem_flatMap.mpr ⟨(addresses inventory)[block], List.getElem_mem block.isLt,
    List.mem_map.mpr ⟨op, hop, rfl⟩⟩

theorem reconstruct (c : CertifiedCodeBlock.Certificate code) (width : Nat)
    (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width code.n place inventory = true) (ρ : Density width)
    (h : AddressedExecution.GlobalSpace code width place inventory ρ) :
    EncodingIsometry.encodeDensity
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix
        ((InventoryPhysicalLayout.full width code.n code.k place inventory
            layout c.block).matrix.conjTranspose * ρ *
          (InventoryPhysicalLayout.full width code.n code.k place inventory
            layout c.block).matrix) =
      ρ := by
  apply EncodedActiveReset.reconstruct
  intro S hS
  have hm := checks_declared c width place inventory layout S hS
  have hh := (InventoryRegisterActions.parent_actions c width place inventory layout S hm).2
  simpa only [hh] using! h S hm

#verify_clean full_check_exists
#verify_clean placed_signed
#verify_clean checks_declared
#verify_clean reconstruct

end FormalRV.Compile.InventoryRegisterChecks
