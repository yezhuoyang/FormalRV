import FormalRV.Compile.Register.Cursor.CursorRegister
import FormalRV.Compile.Register.Partial.PartialLogicalReduction
import FormalRV.Compile.Register.Inventory.InventorySignedDelivery

/-!
# Signed delivery followed by cursor observation

This module reduces actual signed delivery followed by a generated cursor observation to a purely
logical operation, on encoded inputs (`encoded`) and on every operator in the declared codespace
(`supported`). This leaves the finite source-port rebinding identity, without any remaining
caller-supplied physical encoder, delivery equation or decoding law.
-/

namespace FormalRV.Compile.CursorDeliveryReduction

open AddressedPauliMatrix TranslationValidation PreparationExecution
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open scoped Matrix

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat} {place : Placement}
  {inventory : List GroundFactor} {species : MagicSpecies} {family : String}
  {band : TargetExecution.Pair} {ports : Ports}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)
  (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code)
  (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)

theorem encoded (ρ : Density (code.k * (addresses inventory).length +
      (width - code.n * (addresses inventory).length))) :
    (CursorRegister.observation cursor layout block).run
        ((InventorySignedDelivery.carrier delivery layout block).targetChannel
          (EncodingIsometry.encodeDensity (CursorRegister.full layout block).matrix ρ)) =
      PartialLogicalReduction.run (CursorRegister.layout cursor)
        (EncodedBlockReset.resetAlong (InventorySignedDelivery.logicalPartition delivery)
          (EncodedResourceReset.prepared (SignedResourceChart.zero code.k species) (ket species))
          ρ) := by
  rw [CursorRegister.full, InventorySignedDelivery.encoded]
  exact PartialLogicalReduction.encoded (CursorRegister.layout cursor)
    (CursorRegister.full layout block) _

theorem supported (ρ : Density width)
    (hρ : AddressedExecution.GlobalSpace code width place inventory ρ) :
    (CursorRegister.observation cursor layout block).run
        ((InventorySignedDelivery.carrier delivery layout block).targetChannel ρ) =
      PartialLogicalReduction.run (CursorRegister.layout cursor)
        (EncodedBlockReset.resetAlong (InventorySignedDelivery.logicalPartition delivery)
          (EncodedResourceReset.prepared (SignedResourceChart.zero code.k species) (ket species))
          ((CursorRegister.full layout block).matrix.conjTranspose * ρ *
            (CursorRegister.full layout block).matrix)) := by
  have he := encoded delivery layout block cursor
    ((CursorRegister.full layout block).matrix.conjTranspose * ρ *
      (CursorRegister.full layout block).matrix)
  have hr := InventoryRegisterChecks.reconstruct block width place inventory layout ρ hρ
  change EncodingIsometry.encodeDensity (CursorRegister.full layout block).matrix
    ((CursorRegister.full layout block).matrix.conjTranspose * ρ *
      (CursorRegister.full layout block).matrix) = ρ at hr
  rw [hr] at he
  exact he

#verify_clean encoded
#verify_clean supported

end FormalRV.Compile.CursorDeliveryReduction
