import FormalRV.Compile.Register.Cursor.CursorPreparationQuantum
import FormalRV.Compile.Register.Inventory.InventoryDeliveryModel
import FormalRV.Compile.Register.Cursor.CursorOrdinaryReplay

/-!
# Cursor replay implementing canonical source preparation

This module proves `correct`: the generated cursor replay implements canonical source preparation.
The resource request, destination bounds and fresh active bindings are checked independently of
quantum inputs.
-/

namespace FormalRV.Compile.CursorPreparationReplay

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open AddressedPauliMatrix TranslationValidation PreparationExecution
open DynamicPreparationSimulation (AtCursor)

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {place : Placement} {before : GuardedPreparationCursor.Cursor}
  {ctx : Instrument.Context} {species : MagicSpecies}
  {destination : FormalRV.Shor.Program.GateLang.GExpr}

theorem correct
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory before.ports)
    (layout : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      before.ports.family (before.ports.band species) = true)
    (fresh : CursorFreshness.Valid before.ports)
    (bounds : dataCapacity + ctx.index destination + arity species ≤ sourceWidth)
    (initial : CReg → Nat → Bool) :
    GuardedObservation.Simulates (CanonicalPreparation.sourceLeaf dataCapacity sourceWidth)
      (GuardedObservation.observe
        (CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
          layout block) initial)
      (AtCursor (AddressedExecution.GlobalSpace code width place inventory) before)
      (AtCursor (AddressedExecution.GlobalSpace code width place inventory)
        (before.prepare true species (ctx.index destination)))
      (.leaf ctx (.prepMagic species destination))
      (DynamicReplay.tracked
        (TargetExecution.densityLeaf (AddressedExecution.model width place) code
          (InventoryDeliveryModel.delivery layout block))
        (.leaf ctx (.prepMagic species destination))
        (.preparation species before.ports.family (before.ports.band species))) := by
  intro state hs
  rcases state with ⟨cursorState, physical⟩
  obtain ⟨heq, valid⟩ := hs
  change cursorState = before at heq
  subst cursorState
  let hk := (EmittedSignedDelivery.checked_parts delivery).2.1
  let next := CursorRebinding.certificate delivery cursor hk (ctx.index destination) fresh
  have hbefore := CursorObservationFamily.exact cursor layout block
  have hafter := CursorObservationFamily.exact next layout block
  change CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
    layout block before.addressing = CursorRegister.observation cursor layout block at hbefore
  change CursorObservationFamily.generate code dataCapacity sourceWidth width place inventory
    layout block (before.prepare true species (ctx.index destination)).addressing =
      CursorRegister.observation next layout block at hafter
  have hquantum := CursorPreparationQuantum.supported delivery cursor fresh
    (ctx.index destination) bounds layout block physical.quantum valid
  have hu : DynamicReplay.update (.leaf ctx (.prepMagic species destination))
      (.preparation species before.ports.family (before.ports.band species)) before =
        before.prepare true species (ctx.index destination) := rfl
  constructor
  · simp only [SourceExecution.run, CanonicalPreparation.sourceLeaf, CanonicalPreparation.carrier,
      dite_eq_left bounds, GuardedObservation.observe, DynamicReplay.tracked,
      TargetExecution.densityLeaf, InventoryDeliveryModel.checked layout block delivery,
      List.map_cons, List.map_nil, hu]
    simp only [ObservedPreparationExecution.observeState, ObservedPreparationExecution.liftState,
      hbefore, hafter]
    congr 3
    simpa only [ObservedPreparationExecution.LogicalCarrier.carrier, Carrier.targetChannel,
      Carrier.prepared, Matrix.one_mulVec, EncodedBlockReset.resetAlong] using! hquantum.symm
  · intro output hout
    simp only [DynamicReplay.tracked, TargetExecution.densityLeaf,
      InventoryDeliveryModel.checked layout block delivery, List.map_cons, List.map_nil,
      List.mem_singleton] at hout
    subst output
    exact ⟨hu, InventorySignedDelivery.globalSpace delivery layout block physical.quantum valid⟩

#verify_clean correct

end FormalRV.Compile.CursorPreparationReplay
