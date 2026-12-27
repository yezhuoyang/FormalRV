import FormalRV.Compile.Register.Cursor.CursorFreshness
import FormalRV.Compile.Register.Cursor.CursorLogicalLayout
import FormalRV.Compile.Register.Inventory.InventoryResourceSelection
import FormalRV.Compile.Register.Inventory.InventoryPhysicalLayout
import FormalRV.Compile.Register.Disjoint.DisjointLogicalSelection
import FormalRV.Compile.Register.Partial.PartialLogicalShadow

/-!
# Disjoint source selection and fresh resource slots

The old source selection and every logical slot of the newly prepared resource are disjoint. This module names
the resource slots (`base`, `ordered`, `resource`) and the common chart wires (`master`, `resourceWire`,
`sourceWire`), and proves injectivity and disjointness (`base_injective`, `ordered_injective`, `fresh_base`,
`fresh_resource`, `master_resource_wire`, `master_source_wire`). Freshness supplies this from actual cursor
bindings and emitted allocation bands.
-/

namespace FormalRV.Compile.CursorResourceSelection

open AddressedPauliMatrix TranslationValidation PreparationExecution
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax

variable {code : CodeBlock} {width dataCapacity sourceWidth : Nat} {place : Placement}
  {inventory : List GroundFactor} {species : MagicSpecies} {family : String}
  {band : TargetExecution.Pair}
  (delivery : PreparationDeliveryLayout.check code width place inventory species family band = true)

def base (b : Fin (arity species)) (slot : Fin code.k) :
    Fin (code.k * (addresses inventory).length) :=
  BlockRegister.wire code.k (addresses inventory).length
    (InventoryResourceSelection.block delivery b) slot

theorem coordinate (b : Fin (arity species)) (slot : Fin code.k) :
    InventoryLogicalLayout.coordinate code.k inventory (family, band.1 + b.val, slot.val) =
      some (base delivery b slot) := by
  simp [InventoryLogicalLayout.coordinate, InventoryResourceSelection.declared delivery b,
    slot.isLt, base, BlockRegister.wire, InventoryResourceSelection.block]

theorem base_injective :
    Function.Injective (fun p : Fin (arity species) × Fin code.k ↦ base delivery p.1 p.2) := by
  intro i j he
  dsimp only at he
  have hp := InventoryLogicalLayout.coordinate_injective code.k inventory
    (family, band.1 + i.1.val, i.2.val) (family, band.1 + j.1.val, j.2.val)
    (base delivery i.1 i.2) (coordinate delivery i.1 i.2)
    (by rw [he]; exact coordinate delivery j.1 j.2)
  apply Prod.ext
  · apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun p : PreparationOutput.Port ↦ p.2.1) hp)
  · exact Fin.ext (congrArg (fun p : PreparationOutput.Port ↦ p.2.2) hp)

def ordered : Fin (code.k * arity species) → Fin (code.k * (addresses inventory).length) :=
  (fun p : Fin (arity species) × Fin code.k ↦ base delivery p.1 p.2) ∘
    (InventoryPhysicalLayout.blockWires code.k (arity species)).symm

theorem ordered_injective : Function.Injective (ordered delivery) :=
  (base_injective delivery).comp (InventoryPhysicalLayout.blockWires _ _).symm.injective

variable {ports : Ports}

theorem fresh_base
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (i : Fin sourceWidth)
    (b : Fin (arity species)) (slot : Fin code.k) :
    cursor.mapping i ≠ some (base delivery b slot) := by
  intro hi
  obtain ⟨port, resolved, hc⟩ := cursor.bound i _ hi
  have he := InventoryLogicalLayout.coordinate_injective code.k inventory port
    (ports.family, (ports.band species).1 + b.val, slot.val) _ hc (coordinate delivery b slot)
  rw [he] at resolved
  rcases CursorFreshness.resolved_older fresh code dataCapacity i.val _ resolved with hf | hb
  · exact hf rfl
  · simp only [Ports.band] at hb
    omega

def mapping (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (extra : Nat) := fun i ↦ (cursor.mapping i).map (Fin.castAdd extra)

def resource (extra : Nat) (i : Fin (code.k * arity species)) :=
  (ordered delivery i).castAdd extra

theorem fresh_resource
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (extra : Nat)
    (i : Fin sourceWidth) (j : Fin (code.k * arity species)) :
    mapping cursor extra i ≠ some (resource delivery extra j) := by
  intro hi
  cases hm : cursor.mapping i with
  | none => simp [mapping, hm] at hi
  | some value =>
    have he : value = ordered delivery j := by simpa [mapping, hm, resource] using! hi
    rw [he] at hm
    dsimp only [ordered, Function.comp_apply] at hm
    exact fresh_base delivery cursor fresh i _ _ hm

def master
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (extra : Nat) :=
  DisjointLogicalSelection.generate
    (PartialLogicalShadow.selection (mapping cursor extra))
    (fun j ↦ (resource delivery extra j).castAdd sourceWidth)
    (PartialLogicalShadow.injective _ (cursor.layout.map (Fin.castAddEmb extra)))
    ((Fin.castAddEmb sourceWidth).injective.comp
      ((Fin.castAddEmb extra).injective.comp (ordered_injective delivery)))
    (fun i j ↦ PartialLogicalShadow.fresh_disjoint _ (resource delivery extra j)
      (fun source ↦ fresh_resource delivery cursor fresh extra source j) i)

theorem master_resource_wire
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (extra : Nat) (j : Fin (code.k * arity species)) :
    ((master delivery cursor fresh extra).permutation
      ((j.natAdd sourceWidth).castAdd
        ((code.k * (addresses inventory).length + extra + sourceWidth) -
          (sourceWidth + code.k * arity species)))).val = (ordered delivery j).val :=
  DisjointLogicalSelection.right_wire _ _ _ _ _ j

theorem master_source_wire
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (extra : Nat) (i : Fin sourceWidth) :
    ((master delivery cursor fresh extra).permutation
      ((i.castAdd (code.k * arity species)).castAdd
        ((code.k * (addresses inventory).length + extra + sourceWidth) -
          (sourceWidth + code.k * arity species)))).val =
      (PartialLogicalShadow.selection (mapping cursor extra) i).val :=
  DisjointLogicalSelection.left_wire _ _ _ _ _ i

def resourceWire
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (extra : Nat) (j : Fin (code.k * arity species)) : Nat :=
  ((master delivery cursor fresh extra).permutation
    ((j.natAdd sourceWidth).castAdd
      ((code.k * (addresses inventory).length + extra + sourceWidth) -
        (sourceWidth + code.k * arity species)))).val

def sourceWire
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (extra : Nat) (i : Fin sourceWidth) : Nat :=
  ((master delivery cursor fresh extra).permutation
    ((i.castAdd (code.k * arity species)).castAdd
      ((code.k * (addresses inventory).length + extra + sourceWidth) -
        (sourceWidth + code.k * arity species)))).val

theorem resourceWire_eq
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (extra : Nat) (j : Fin (code.k * arity species)) :
    resourceWire delivery cursor fresh extra j = (ordered delivery j).val :=
  master_resource_wire delivery cursor fresh extra j

theorem sourceWire_eq
    (delivery : PreparationDeliveryLayout.check code width place inventory species
      ports.family (ports.band species) = true)
    (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
    (fresh : CursorFreshness.Valid ports) (extra : Nat) (i : Fin sourceWidth) :
    sourceWire delivery cursor fresh extra i =
      (PartialLogicalShadow.selection (mapping cursor extra) i).val :=
  master_source_wire delivery cursor fresh extra i

#verify_clean resourceWire_eq
#verify_clean sourceWire_eq
#verify_clean coordinate
#verify_clean base_injective
#verify_clean ordered_injective
#verify_clean fresh_base
#verify_clean fresh_resource
#verify_clean master
#verify_clean master_resource_wire
#verify_clean master_source_wire

end FormalRV.Compile.CursorResourceSelection
