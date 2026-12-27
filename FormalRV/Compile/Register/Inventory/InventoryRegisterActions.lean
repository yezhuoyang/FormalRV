import FormalRV.Compile.Register.Inventory.InventoryRegister
import FormalRV.Compile.Register.AddressedTensorTransport

/-!
# Logical actions of the whole-inventory encoder at virtual addresses

This module proves the logical actions of the generated whole-inventory encoder at the actual virtual
addresses. The declaration, block number, local logical slot, signed operator and physical layout are
the same data consumed by the compiler's addressed interpreter. `local_intertwines` and
`declared_intertwines` show that the encoder intertwines logical and placed physical operators,
`stabilizer_fixed` that each placed stabilizer fixes the encoder, `parent_actions` that every
interpreter check fixes the full encoder and is self-adjoint, and `encoded_globalSpace` that encoded
densities lie in the interpreter's `GlobalSpace`.
-/

namespace FormalRV.Compile.InventoryRegisterActions

open AddressedPauliMatrix TranslationValidation SignedPauliMatrix
open BlockRegister BlockRegisterOperators SystemTensorEmbedding SystemTensorPermutation
open FormalRV.PauliRotation

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem local_intertwines (c : CertifiedCodeBlock.Certificate code) (width : Nat)
    (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width code.n place inventory = true)
    (block : Fin (addresses inventory).length) (p : FormalRV.Framework.PauliSem.PauliString)
    (a : Matrix (Fin (2 ^ code.k)) (Fin (2 ^ code.k)) ℂ)
    (h : signedMatrix code.n p * c.block.matrix = c.block.matrix * a) :
    signedMatrix width (ambient width code.n (place (addresses inventory)[block]) p) *
          (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix =
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix *
          embed (code.k * (addresses inventory).length)
            (width - code.n * (addresses inventory).length)
              (BlockRegister.onPort a (addresses inventory).length block) := by
  let count := (addresses inventory).length
  let extra := width - code.n * count
  let σ := (InventoryPhysicalLayout.generate width code.n place inventory layout).val
  have ha := BlockRegister.intertwines c.block _ _ h count block
  rw [onPort_signed] at ha
  have ht := AddressedTensorTransport.padded_intertwines (BlockRegister.certificate c.block count)
    (BlockEncoding.identity (Fin (2 ^ extra))) σ _ _ ha
  have matching (i : Fin code.n) : place (addresses inventory)[block] i.val =
      (σ ((wire code.n count block i).castAdd extra)).val := by
    have hw : wire code.n count block i =
        InventoryPhysicalLayout.blockWires code.n count (block, i) := by
      apply Fin.ext
      simp [wire, InventoryPhysicalLayout.blockWires, finProdFinEquiv_apply_val, Nat.add_comm]
    rw [hw]
    exact (InventoryPhysicalLayout.generated_wire width code.n place inventory layout block i).symm
  have hm := AddressedTensorTransport.addressed_matrix (code.n * count) extra code.n
    (fun i ↦ code.n * block.val + i) (place (addresses inventory)[block])
    (fun i hi ↦ (wire code.n count block ⟨i, hi⟩).isLt)
    (fun i _ j _ he ↦ Nat.add_left_cancel he) σ matching p
  rw [hm] at ht
  have dimension : code.n * count + extra = width :=
    Nat.add_sub_of_le (InventoryPhysicalLayout.capacity width code.n place inventory layout)
  have hr := BlockEncoding.reindex_intertwines _ _ _ ht
    (finCongr (congrArg (2 ^ ·) dimension)).symm (Equiv.refl _)
  rw [AddressedTensorTransport.signed_cast dimension] at hr
  exact hr

theorem declared_intertwines (c : CertifiedCodeBlock.Certificate code) (width : Nat)
    (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width code.n place inventory = true)
    (block : Fin (addresses inventory).length) (slot : Fin code.k)
    (kind : FormalRV.PPM.Prog.PKind) :
    ∃ p, CodeInterpretation.selectedLogical code kind slot.val = some p ∧
      signedMatrix width (ambient width code.n (place (addresses inventory)[block]) p) *
          (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix =
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix *
          axisMat (code.k * (addresses inventory).length +
            (width - code.n * (addresses inventory).length))
              [⟨code.k * block.val + slot.val, kind⟩] := by
  obtain ⟨p, hp, ha⟩ := c.logical_action kind slot
  refine ⟨p, hp, ?_⟩
  have ht := local_intertwines c width place inventory layout block p _ ha
  rw [CanonicalLogicalAction.logical_word_axis, onPort_axis,
    axisMat_embed _ _ _ kind (wire code.k (addresses inventory).length block slot).isLt] at ht
  exact ht

theorem onPort_one (width count : Nat) (port : Fin count) :
    BlockRegister.onPort (1 : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) count port = 1 := by
  have he : BlockEncoding.onPort (1 : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
      count port = 1 := by rw [onPort_family]; simp only [ite_self, family_one]
  ext i j
  simp [BlockRegister.onPort, he, Matrix.submatrix_apply, Matrix.one_apply]

theorem stabilizer_fixed (c : CertifiedCodeBlock.Certificate code) (width : Nat)
    (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width code.n place inventory = true)
    (block : Fin (addresses inventory).length)
    (op : FormalRV.QParamQEC.Syntax.CodeOper) (hop : op ∈ code.stabs) :
    signedMatrix width (ambient width code.n (place (addresses inventory)[block])
        (CodeInterpretation.denseOper code.n op)) *
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix =
      (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix := by
  have ha : signedMatrix code.n (CodeInterpretation.denseOper code.n op) * c.block.matrix =
      c.block.matrix * (1 : Matrix (Fin (2 ^ code.k)) (Fin (2 ^ code.k)) ℂ) := by
    simpa only [Matrix.mul_one] using! c.encoding.stabilizer op hop
  have ht := local_intertwines c width place inventory layout block _ _ ha
  simpa only [onPort_one, embed_one, Matrix.mul_one] using! ht

theorem parent_actions (c : CertifiedCodeBlock.Certificate code) (width : Nat)
    (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width code.n place inventory = true) :
    ∀ S ∈ AddressedExecution.checks code width place inventory,
      S * (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix =
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix ∧
      S.conjTranspose = S := by
  intro S hS
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
  obtain ⟨address, ha, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hp
  obtain ⟨block, rfl⟩ := List.mem_iff_get.mp ha
  refine ⟨stabilizer_fixed c width place inventory layout block op hop, ?_⟩
  exact signedMatrix_hermitian _ _ (CodeInterpretation.denseOper_real code.n op)

theorem encoded_globalSpace (c : CertifiedCodeBlock.Certificate code) (width : Nat)
    (place : Placement) (inventory : List GroundFactor)
    (layout : layoutValid width code.n place inventory = true)
    (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length))) :
    AddressedExecution.GlobalSpace code width place inventory
      (EncodingIsometry.encodeDensity
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix
        ρ) := by
  intro S hS
  obtain ⟨hs, hh⟩ := parent_actions c width place inventory layout S hS
  have hr := congrArg Matrix.conjTranspose hs
  simp only [Matrix.conjTranspose_mul, hh] at hr
  constructor
  · simp only [EncodingIsometry.encodeDensity, ← Matrix.mul_assoc, hs]
  · simp only [EncodingIsometry.encodeDensity, Matrix.mul_assoc, hr]

#verify_clean local_intertwines
#verify_clean declared_intertwines
#verify_clean onPort_one
#verify_clean stabilizer_fixed
#verify_clean parent_actions
#verify_clean encoded_globalSpace

end FormalRV.Compile.InventoryRegisterActions
