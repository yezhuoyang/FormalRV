import FormalRV.Compile.Register.Inventory.InventoryResourceBits
import FormalRV.Compile.Register.Inventory.InventoryRegisterChecks
import FormalRV.Compile.Register.Signed.SignedResourceChart

/-!
# Inventory-aware signed resource delivery

This module defines inventory-aware signed delivery. The same physical chart (`partition`,
`logicalPartition`) fixes both the emitted resource band and the complete encoder factorization into
`resource` and `rest`; all other blocks and ambient bits are `Spectators`. It builds the delivery
`carrier` and proves `selected_bit`, `matrix`, `encoded`, `globalSpace`, `trace` and `positive` for the
delivered state.
-/

namespace FormalRV.Compile.InventorySignedDelivery

open AddressedPauliMatrix TranslationValidation BlockEncoding
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax PreparationExecution
open scoped Matrix Kronecker ComplexOrder

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)
  (layout : layoutValid width code.n place inventory = true)
  (c : CertifiedCodeBlock.Certificate code)

abbrev Spectators (w : Nat) :=
  Space (Fin (2 ^ w)) ((addresses inventory).length - arity species) ×
    Fin (2 ^ (width - code.n * (addresses inventory).length))

noncomputable def partition :=
  (InventoryResourceChart.physicalPartition delivery layout).trans
    (Equiv.prodCongr (Fintype.equivFin (Spectators (code := code) (width := width)
      (inventory := inventory) (species := species) code.n))
        (SignedResourceChart.physical code.n species))

def logicalPartition :=
  (InventoryResourceChart.logicalPartition delivery).trans
    (Equiv.prodCongr (Equiv.refl _)
      (SignedResourceChart.logical (EmittedSignedDelivery.checked_parts delivery).2.1 species).symm)

noncomputable def rest :=
  BlockEncoding.reindex (InventoryResourceChart.rest (inventory := inventory)
    (width := width) (species := species) c.block) (Fintype.equivFin _).symm (Equiv.refl _)

noncomputable def resource :=
  SignedResourceChart.block c (EmittedSignedDelivery.checked_parts delivery).2.1 species

noncomputable def carrier : Carrier (Fin (2 ^ width)) species where
  spectators := Fintype.card (Spectators (code := code) (width := width)
    (inventory := inventory) (species := species) code.n)
  physical := CanonicalDelivery.physicalCard code.n species
  partition := partition delivery layout
  encoder := SignedDelivery.encoder c (EmittedSignedDelivery.checked_parts delivery).2.1 species

theorem selected_bit (state : Fin (2 ^ width)) (i : Fin (arity species)) (slot : Fin code.n) :
    finFunctionFinEquiv.symm (BlockRegister.blockAt
        ((SignedResourceChart.physical code.n species).symm
          ((carrier delivery layout c).partition state).2) i) slot =
      finFunctionFinEquiv.symm state (InventoryResourceBits.wire delivery layout i slot) := by
  obtain ⟨⟨⟨resource, other⟩, extra⟩, rfl⟩ :=
    (InventoryResourceChart.physical delivery layout).surjective state
  have hr : (SignedResourceChart.physical code.n species).symm
      ((carrier delivery layout c).partition
        (InventoryResourceChart.physical delivery layout ((resource, other), extra))).2 =
      resource := by
    change (SignedResourceChart.physical code.n species).symm
      (SignedResourceChart.physical code.n species
        (((InventoryResourceChart.physical delivery layout).symm
          (InventoryResourceChart.physical delivery layout ((resource, other), extra))).1.1)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hr]
  exact (InventoryResourceBits.selected_bit delivery layout resource other extra i slot).symm

theorem matrix :
    (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix =
      ((rest (width := width) (inventory := inventory) (species := species) c).matrix ⊗ₖ
        (resource delivery c).matrix).submatrix
          (partition delivery layout) (logicalPartition delivery) := by
  rw [InventoryResourceChart.matrix_partition delivery layout c.block]
  ext i j
  simp [rest, resource, partition, logicalPartition, SignedResourceChart.block,
    BlockEncoding.reindex, Matrix.kroneckerMap_apply]

theorem encoded (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length))) :
    (carrier delivery layout c).targetChannel
        (EncodingIsometry.encodeDensity
          (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix
          ρ) =
      EncodingIsometry.encodeDensity
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix
        (EncodedBlockReset.resetAlong (logicalPartition delivery)
          (EncodedResourceReset.prepared (SignedResourceChart.zero code.k species) (ket species))
          ρ) := by
  change EncodedBlockReset.resetAlong (partition delivery layout)
    (SignedDelivery.encoder c (EmittedSignedDelivery.checked_parts delivery).2.1 species *ᵥ
      ket species) _ = _
  rw [← SignedResourceChart.prepared c (EmittedSignedDelivery.checked_parts delivery).2.1]
  rw [matrix delivery layout c]
  exact EncodedBlockReset.reset_transport _ _ (resource delivery c).isometry _ _ _ ρ

theorem globalSpace (ρ : Density width)
    (hρ : AddressedExecution.GlobalSpace code width place inventory ρ) :
    AddressedExecution.GlobalSpace code width place inventory
      ((carrier delivery layout c).targetChannel ρ) := by
  let E := (InventoryPhysicalLayout.full width code.n code.k place inventory layout c.block).matrix
  have hr := InventoryRegisterChecks.reconstruct c width place inventory layout ρ hρ
  have he := encoded delivery layout c (E.conjTranspose * ρ * E)
  rw [hr] at he
  rw [he]
  exact InventoryRegisterActions.encoded_globalSpace c width place inventory layout _

theorem trace (ρ : Density width) :
    Matrix.trace ((carrier delivery layout c).targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace _ (SignedDelivery.encoder_isometry c
    (EmittedSignedDelivery.checked_parts delivery).2.1 species) ρ

theorem positive (ρ : Density width) (hρ : ρ.PosSemidef) :
    ((carrier delivery layout c).targetChannel ρ).PosSemidef :=
  PreparationPositivity.carrier_positive _ ρ hρ

#verify_clean matrix
#verify_clean selected_bit
#verify_clean encoded
#verify_clean globalSpace
#verify_clean trace
#verify_clean positive

end FormalRV.Compile.InventorySignedDelivery
