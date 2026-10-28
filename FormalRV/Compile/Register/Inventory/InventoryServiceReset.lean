import FormalRV.Compile.Register.Inventory.InventoryLogicalResourceChart
import FormalRV.Compile.Register.Cursor.CursorShadowDelivery
import FormalRV.Compile.Register.Logical.LogicalSubsystemReset

/-!
# Inventory-aware signed service reset

This module proves that the inventory-aware signed service resets the exact full logical resource
wires. Its source-facing state uses the canonical slot-zero order (`originalIndex`), including the
joint CCZ state. `logical_partition` and `extended_partition` relate the partitions, and `reset` and
`reset_chart` state the reset law.
-/

namespace FormalRV.Compile.InventoryServiceReset

open AddressedPauliMatrix TranslationValidation PreparationExecution SystemTensorEmbedding
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax EncodedBlockReset

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)

def originalIndex :=
  (SignedResourceChart.logical (EmittedSignedDelivery.checked_parts delivery).2.1 species).trans
    (BlockRegister.index code.k (arity species))

theorem logical_partition :
    InventorySignedDelivery.logicalPartition delivery =
      (InventoryLogicalResourceChart.index delivery).symm.trans
        (Equiv.prodCongr (Equiv.refl _) (originalIndex delivery).symm) := by
  ext state <;> simp [InventorySignedDelivery.logicalPartition, InventoryLogicalResourceChart.index,
    originalIndex]

theorem extended_partition (extra : Nat) :
    CursorShadowDelivery.extendPartition (InventorySignedDelivery.logicalPartition delivery) extra =
      (WireObservationChart.extend (InventoryLogicalResourceChart.certificate delivery)
        extra).index.symm.trans
          (Equiv.prodCongr (Equiv.refl _) (originalIndex delivery).symm) := by
  rw [logical_partition delivery]
  ext state <;> rfl

theorem reset (extra : Nat)
    (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length) + extra)) :
    resetAlong
        (CursorShadowDelivery.extendPartition (InventorySignedDelivery.logicalPartition delivery)
          extra)
        (EncodedResourceReset.prepared (SignedResourceChart.zero code.k species) (ket species)) ρ =
      resetAlong
        (WireObservationChart.extend (InventoryLogicalResourceChart.certificate delivery)
          extra).index.symm
        (fun r ↦ EncodedResourceReset.prepared (SignedResourceChart.zero code.k species)
          (ket species) ((SignedResourcePortChart.index
            (EmittedSignedDelivery.checked_parts delivery).2.1 species).symm r)) ρ := by
  rw [extended_partition delivery extra]
  have he := SpectatorReset.reindex
    (WireObservationChart.extend (InventoryLogicalResourceChart.certificate delivery)
      extra).index.symm (Equiv.refl _) (originalIndex delivery)
      (EncodedResourceReset.prepared (SignedResourceChart.zero code.k species) (ket species)) ρ
  simp only [Equiv.refl_symm] at he
  rw [he]
  congr 1
  funext r
  exact SignedResourcePortChart.prepared_index
    (EmittedSignedDelivery.checked_parts delivery).2.1 species _ r

theorem reset_chart {H : Type*} [Fintype H] [DecidableEq H] (extra : Nat)
    (chart : WireObservationChart.Certificate
      (fun j ↦ (CursorResourceSelection.resource delivery
        (width - code.n * (addresses inventory).length) j).castAdd extra) H)
    (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length) + extra)) :
    resetAlong
        (CursorShadowDelivery.extendPartition (InventorySignedDelivery.logicalPartition delivery)
          extra)
        (EncodedResourceReset.prepared (SignedResourceChart.zero code.k species) (ket species)) ρ =
      resetAlong chart.index.symm
        (fun r ↦ EncodedResourceReset.prepared (SignedResourceChart.zero code.k species)
          (ket species) ((SignedResourcePortChart.index
            (EmittedSignedDelivery.checked_parts delivery).2.1 species).symm r)) ρ := by
  rw [reset delivery extra]
  exact LogicalSubsystemReset.chart_independent _ chart _ ρ

#verify_clean reset_chart
#verify_clean logical_partition
#verify_clean extended_partition
#verify_clean reset

end FormalRV.Compile.InventoryServiceReset
