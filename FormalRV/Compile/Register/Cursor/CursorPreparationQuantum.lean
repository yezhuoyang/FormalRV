import FormalRV.Compile.Register.Inventory.InventoryServiceReset
import FormalRV.Compile.Register.Cursor.CursorResourceObservation
import FormalRV.Compile.Register.Disjoint.DisjointRebindingQuantum

/-!
# Canonical source preparation from signed inventory delivery

This module derives canonical source preparation from the actual signed inventory delivery and generated
cursor rebinding (`after_chart`, `logical`). The equation holds for every operator in the declared global
codespace (`supported`).
-/

namespace FormalRV.Compile.CursorPreparationQuantum

set_option maxHeartbeats 400000

open AddressedPauliMatrix TranslationValidation PreparationExecution EncodedBlockReset
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax

private theorem index_cast {source width : Nat} {H : Type*}
    {p q : Fin source → Fin width} (h : p = q)
    (chart : WireObservationChart.Certificate p H) : (h ▸ chart).index = chart.index := by
  cases h
  rfl

variable {code : CodeBlock} {width dataCapacity sourceWidth : Nat} {place : Placement}
  {inventory : List GroundFactor} {species : MagicSpecies} {ports : Ports}
  (delivery : PreparationDeliveryLayout.check code width place inventory species
    ports.family (ports.band species) = true)
  (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
  (fresh : CursorFreshness.Valid ports)

theorem after_chart (hk : 0 < code.k) (destination : Nat)
    (bounds : dataCapacity + destination + arity species ≤ sourceWidth) (extra : Nat)
    (ρ : Density (code.k * (addresses inventory).length + extra + sourceWidth)) :
    BlockObservation.reduce (ρ.submatrix
        (CursorResourceObservation.after delivery cursor fresh hk destination bounds extra).index
        (CursorResourceObservation.after delivery cursor fresh hk destination bounds extra).index) =
      DisjointRebindingQuantum.after
        (PartialLogicalShadow.selection (CursorResourceSelection.mapping cursor extra))
        (fun j ↦ (CursorResourceSelection.resource delivery extra j).castAdd sourceWidth)
        (CursorRebindingChart.sourcePort destination bounds) (CursorRebindingChart.resourcePort hk)
        (CanonicalPreparationChart.fromBound sourceWidth (dataCapacity + destination)
          (arity species) bounds) (SignedResourcePortChart.certificate hk species)
        (PartialLogicalShadow.injective _ (cursor.layout.map (Fin.castAddEmb extra)))
        ((Fin.castAddEmb sourceWidth).injective.comp
          ((Fin.castAddEmb extra).injective.comp
            (CursorResourceSelection.ordered_injective delivery)))
        (fun i j ↦ PartialLogicalShadow.fresh_disjoint _
          (CursorResourceSelection.resource delivery extra j)
          (fun source ↦ CursorResourceSelection.fresh_resource delivery cursor fresh extra source j)
          i) ρ := by
  unfold CursorResourceObservation.after
  rw [index_cast]
  rfl

theorem logical (destination : Nat)
    (bounds : dataCapacity + destination + arity species ≤ sourceWidth)
    (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length))) :
    PartialLogicalShadowObservation.observe
        (CursorRegister.layout (width := width) (CursorRebinding.certificate delivery cursor
          (EmittedSignedDelivery.checked_parts delivery).2.1 destination fresh))
        (resetAlong
          (CursorShadowDelivery.extendPartition (InventorySignedDelivery.logicalPartition delivery)
            sourceWidth)
          (EncodedResourceReset.prepared (SignedResourceChart.zero code.k species) (ket species))
          (PartialLogicalShadowObservation.extend (sourceWidth := sourceWidth) ρ)) =
      resetAlong (CanonicalPreparation.partition sourceWidth (dataCapacity + destination)
        (arity species) bounds) (ket species)
          (PartialLogicalReduction.run (CursorRegister.layout (width := width) cursor) ρ) := by
  let extra := width - code.n * (addresses inventory).length
  let hk := (EmittedSignedDelivery.checked_parts delivery).2.1
  let p := PartialLogicalShadow.selection (CursorResourceSelection.mapping cursor extra)
  let q := fun j ↦ (CursorResourceSelection.resource delivery extra j).castAdd sourceWidth
  let hp := PartialLogicalShadow.injective _ (cursor.layout.map (Fin.castAddEmb extra))
  let hq := (Fin.castAddEmb sourceWidth).injective.comp
    ((Fin.castAddEmb extra).injective.comp (CursorResourceSelection.ordered_injective delivery))
  have hd : ∀ i j, p i ≠ q j := fun i j ↦ PartialLogicalShadow.fresh_disjoint _
    (CursorResourceSelection.resource delivery extra j)
    (fun source ↦ CursorResourceSelection.fresh_resource delivery cursor fresh extra source j) i
  rw [InventoryServiceReset.reset_chart (width := width) delivery sourceWidth
    (DisjointLogicalChart.resource p q hp hq hd)]
  rw [CursorResourceObservation.after_observation (width := width)
    delivery cursor fresh hk destination bounds]
  have he := DisjointRebindingQuantum.reset_packed p q
    (CursorRebindingChart.sourcePort destination bounds) (CursorRebindingChart.resourcePort hk)
    (CanonicalPreparationChart.fromBound sourceWidth (dataCapacity + destination)
      (arity species) bounds) (SignedResourcePortChart.certificate hk species) hp hq hd
    (SignedResourceChart.zero code.k species) (ket species)
    (PartialLogicalShadowObservation.extend (sourceWidth := sourceWidth) ρ)
  change _ = resetAlong _ _ (BlockObservation.reduce
    ((PartialLogicalShadowObservation.extend (sourceWidth := sourceWidth) ρ).submatrix
      (CursorResourceObservation.before delivery cursor fresh extra).index
      (CursorResourceObservation.before delivery cursor fresh extra).index)) at he
  rw [CursorResourceObservation.quantum_before (width := width) delivery cursor fresh] at he
  rw [after_chart delivery cursor fresh hk destination bounds]
  exact he

theorem supported (destination : Nat)
    (bounds : dataCapacity + destination + arity species ≤ sourceWidth)
    (layout : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ρ : Density width)
    (hρ : AddressedExecution.GlobalSpace code width place inventory ρ) :
    (CursorRegister.observation (CursorRebinding.certificate delivery cursor
        (EmittedSignedDelivery.checked_parts delivery).2.1 destination fresh) layout block).run
        ((InventorySignedDelivery.carrier delivery layout block).targetChannel ρ) =
      resetAlong (CanonicalPreparation.partition sourceWidth (dataCapacity + destination)
        (arity species) bounds) (ket species)
        ((CursorRegister.observation cursor layout block).run ρ) := by
  rw [CursorShadowDelivery.supported delivery layout block _ ρ hρ,
    logical (width := width) delivery cursor fresh destination bounds]
  exact congrArg
    (resetAlong (CanonicalPreparation.partition sourceWidth (dataCapacity + destination)
      (arity species) bounds) (ket species))
    (PartialLogicalReduction.observation (CursorRegister.layout (width := width) cursor)
      (CursorRegister.full layout block) ρ).symm

#verify_clean after_chart
#verify_clean logical
#verify_clean supported

end FormalRV.Compile.CursorPreparationQuantum
