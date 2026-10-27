import FormalRV.Compile.Register.Cursor.CursorDeliveryReduction
import FormalRV.Compile.Register.Partial.PartialLogicalShadowObservation
import FormalRV.Compile.Register.SpectatorReset

/-!
# Signed delivery on the totalized source register

The actual signed delivery can be analyzed on the totalized source register. The added zero shadows remain
spectators of the reset (`extendPartition`, `extend_reset`), and observation is the existing cursor
observation (`supported`).
-/

namespace FormalRV.Compile.CursorShadowDelivery

open AddressedPauliMatrix TranslationValidation PreparationExecution SystemTensorEmbedding
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open scoped Matrix Kronecker

def extendPartition {storageWidth : Nat} {S R : Type*}
    (partition : Fin (2 ^ storageWidth) ≃ S × R) (sourceWidth : Nat) :=
  (paddingIndex storageWidth sourceWidth).symm.trans (SpectatorReset.partition partition)

theorem extend_reset {storageWidth sourceWidth : Nat} {S R : Type*}
    [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]
    (partition : Fin (2 ^ storageWidth) ≃ S × R) (ψ : R → ℂ)
    (ρ : Density storageWidth) :
    PartialLogicalShadowObservation.extend (sourceWidth := sourceWidth)
        (EncodedBlockReset.resetAlong partition ψ ρ) =
      EncodedBlockReset.resetAlong (extendPartition partition sourceWidth) ψ
        (PartialLogicalShadowObservation.extend ρ) :=
  (SpectatorReset.transport partition (paddingIndex storageWidth sourceWidth).symm ψ ρ
    (pureDensity (fun i : Fin (2 ^ sourceWidth) ↦ if i = 0 then 1 else 0))).symm

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat} {place : Placement}
  {inventory : List GroundFactor} {species : MagicSpecies} {family : String}
  {band : TargetExecution.Pair} {ports : Ports}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)
  (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code)
  (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)

theorem supported (ρ : Density width)
    (hρ : AddressedExecution.GlobalSpace code width place inventory ρ) :
    (CursorRegister.observation cursor layout block).run
        ((InventorySignedDelivery.carrier delivery layout block).targetChannel ρ) =
      PartialLogicalShadowObservation.observe (CursorRegister.layout cursor)
        (EncodedBlockReset.resetAlong
          (extendPartition (InventorySignedDelivery.logicalPartition delivery) sourceWidth)
          (EncodedResourceReset.prepared (SignedResourceChart.zero code.k species) (ket species))
          (PartialLogicalShadowObservation.extend
            ((CursorRegister.full layout block).matrix.conjTranspose * ρ *
              (CursorRegister.full layout block).matrix))) := by
  rw [CursorDeliveryReduction.supported delivery layout block cursor ρ hρ]
  rw [← PartialLogicalShadowObservation.correct, extend_reset]

#verify_clean extend_reset
#verify_clean supported

end FormalRV.Compile.CursorShadowDelivery
