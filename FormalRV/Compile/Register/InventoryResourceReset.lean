import FormalRV.Compile.Register.InventoryResourceChart
import FormalRV.Compile.Register.InventoryRegisterChecks

/-! Reset of an actual selected inventory band preserves the declared signed code space.
The input may be any supported operator, including entanglement between blocks and spectators. -/
namespace FormalRV.Compile.InventoryResourceReset

open AddressedPauliMatrix TranslationValidation BlockEncoding InventoryResourceChart
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax PreparationExecution
open scoped Matrix

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)
  (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code)

noncomputable def decode (ρ : Density width) :=
  Matrix.conjTranspose
    (InventoryPhysicalLayout.full width code.n code.k place inventory layout block.block).matrix *
      ρ *
      (InventoryPhysicalLayout.full width code.n code.k place inventory layout block.block).matrix

theorem supported (ψ : Space (Fin (2 ^ code.k)) (arity species) → ℂ) (ρ : Density width)
    (hρ : AddressedExecution.GlobalSpace code width place inventory ρ) :
    EncodedBlockReset.resetAlong (physicalPartition delivery layout)
        ((repeated block.block (arity species)).matrix *ᵥ ψ) ρ =
      EncodingIsometry.encodeDensity
        (InventoryPhysicalLayout.full width code.n code.k place inventory layout block.block).matrix
        (EncodedBlockReset.resetAlong (logicalPartition delivery) ψ (decode layout block ρ)) := by
  have he := InventoryResourceChart.reset delivery layout block.block ψ (decode layout block ρ)
  have hr := InventoryRegisterChecks.reconstruct block width place inventory layout ρ hρ
  change EncodingIsometry.encodeDensity
    (InventoryPhysicalLayout.full width code.n code.k place inventory layout block.block).matrix
      (decode layout block ρ) = ρ at hr
  rw [hr] at he
  exact he

theorem globalSpace (ψ : Space (Fin (2 ^ code.k)) (arity species) → ℂ) (ρ : Density width)
    (hρ : AddressedExecution.GlobalSpace code width place inventory ρ) :
    AddressedExecution.GlobalSpace code width place inventory
      (EncodedBlockReset.resetAlong (physicalPartition delivery layout)
        ((repeated block.block (arity species)).matrix *ᵥ ψ) ρ) := by
  rw [supported delivery layout block ψ ρ hρ]
  exact InventoryRegisterActions.encoded_globalSpace block width place inventory layout _

#verify_clean supported
#verify_clean globalSpace

end FormalRV.Compile.InventoryResourceReset
