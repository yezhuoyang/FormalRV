import FormalRV.Compile.Register.Inventory.InventorySignedDelivery

/-! Ideal delivery semantics generated from the declared inventory and signed code. Invalid
resource requests have no output; the execution certifier checks every reachable request. -/
namespace FormalRV.Compile.InventoryDeliveryModel

open AddressedPauliMatrix TranslationValidation PreparationExecution
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open scoped ComplexOrder

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  (layout : layoutValid width code.n place inventory = true)
  (block : CertifiedCodeBlock.Certificate code)

noncomputable def delivery (species : MagicSpecies) (family : String)
    (band : TargetExecution.Pair) : TargetExecution.Step (Density width) := fun state ↦
  if h : PreparationDeliveryLayout.check code width place inventory species family band = true then
    [{ state with quantum :=
        (InventorySignedDelivery.carrier h layout block).targetChannel state.quantum }]
  else []

theorem checked {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}
    (h : PreparationDeliveryLayout.check code width place inventory species family band = true)
    (state : TargetExecution.State (Density width)) :
    delivery layout block species family band state =
      [{ state with quantum :=
          (InventorySignedDelivery.carrier h layout block).targetChannel state.quantum }] := by
  simp only [delivery, dite_eq_left h]

theorem positive (species : MagicSpecies) (family : String) (band : TargetExecution.Pair)
    (state : TargetExecution.State (Density width)) (hs : state.quantum.PosSemidef)
    (next : TargetExecution.State (Density width))
    (hn : next ∈ delivery layout block species family band state) : next.quantum.PosSemidef := by
  unfold delivery at hn
  split at hn
  · rename_i h
    obtain rfl := List.mem_singleton.mp hn
    exact InventorySignedDelivery.positive h layout block _ hs
  · simp at hn

#verify_clean checked
#verify_clean positive

end FormalRV.Compile.InventoryDeliveryModel
