import FormalRV.Compile.Register.Cursor.CursorResourceSelection
import FormalRV.Compile.Register.Partial.PartialLogicalRebind
import FormalRV.Compile.Register.Cursor.CursorObservationFamily

/-!
# Post-preparation cursor rebinding

This module generates the post-preparation cursor from the accepted old cursor and the actual fresh delivery
band: `resource` names the fresh resource ports, `mapping` the rebound source mapping and `certificate` its
layout certificate (`generate_complete`). The coordinate update is proved from `Ports.bind`, including sparse
source holes (`resolve_outside`, `resolved`, `lifted_mapping`), and `shadow_outside`, `shadow_inside`,
`shadow_inside_master` and `shadow_outside_master` give the zero-shadow coordinates inside and outside the
destination.
-/

namespace FormalRV.Compile.CursorRebinding

open AddressedPauliMatrix TranslationValidation PreparationExecution
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax

variable {code : CodeBlock} {width dataCapacity sourceWidth : Nat} {place : Placement}
  {inventory : List GroundFactor} {species : MagicSpecies} {ports : Ports}
  (delivery : PreparationDeliveryLayout.check code width place inventory species
    ports.family (ports.band species) = true)
  (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
  (hk : 0 < code.k) (destination : Nat)

def resource (i : Fin (arity species)) := CursorResourceSelection.base delivery i ⟨0, hk⟩

def mapping := PartialLogicalRebind.mapping cursor.mapping (resource delivery hk)
  (dataCapacity + destination)

theorem resolve_outside (i : Fin sourceWidth)
    (h : ¬(dataCapacity + destination ≤ i.val ∧
      i.val < dataCapacity + destination + arity species)) :
    PreparationOutput.resolve code dataCapacity (ports.bind species destination) i.val =
      PreparationOutput.resolve code dataCapacity ports i.val := by
  unfold PreparationOutput.resolve
  split
  · rfl
  · rename_i hd
    exact Ports.bind_other ports species destination (i.val - dataCapacity) (by omega)

theorem resolved (i : Fin sourceWidth) :
    CursorLogicalLayout.resolve code dataCapacity inventory (ports.bind species destination) i.val =
      .ok (mapping delivery cursor hk destination i) := by
  by_cases h : dataCapacity + destination ≤ i.val ∧
      i.val < dataCapacity + destination + arity species
  · let offset : Fin (arity species) := ⟨i.val - (dataCapacity + destination), by omega⟩
    have hi : i.val = dataCapacity + (destination + offset.val) := by
      dsimp [offset]
      omega
    have hr := PreparationOutput.resolve_bound code dataCapacity ports species destination
      offset.val offset.isLt
    have hc := CursorResourceSelection.coordinate delivery offset ⟨0, hk⟩
    simp only [Ports.band] at hc
    rw [CursorLogicalLayout.resolve, hi, hr]
    dsimp only
    rw [hc]
    simp [mapping, PartialLogicalRebind.mapping, h, resource, offset]
    rfl
  · rw [CursorLogicalLayout.resolve, resolve_outside destination i h]
    change CursorLogicalLayout.resolve code dataCapacity inventory ports i.val = _
    rw [cursor.resolved i]
    simp [mapping, PartialLogicalRebind.mapping, h]

include delivery cursor hk in
def certificate (fresh : CursorFreshness.Valid ports) :
    CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory
      (ports.bind species destination) where
  mapping := mapping delivery cursor hk destination
  resolved := resolved delivery cursor hk destination
  layout := PartialLogicalRebind.certificate cursor.mapping (resource delivery hk)
    (dataCapacity + destination) cursor.layout
    (fun i j h ↦ congrArg Prod.fst (CursorResourceSelection.base_injective delivery
      (a₁ := (i, ⟨0, hk⟩)) (a₂ := (j, ⟨0, hk⟩)) h))
    (fun i j ↦ CursorResourceSelection.fresh_base delivery cursor fresh i j ⟨0, hk⟩)

include delivery cursor hk in
theorem generate_complete (fresh : CursorFreshness.Valid ports) :
    (CursorLogicalLayout.generate code dataCapacity sourceWidth inventory
      (ports.bind species destination)).isOk = true :=
  CursorObservationFamily.generate_complete (certificate delivery cursor hk destination fresh)

theorem lifted_mapping (fresh : CursorFreshness.Valid ports) (extra : Nat) (i : Fin sourceWidth) :
    CursorResourceSelection.mapping (certificate delivery cursor hk destination fresh) extra i =
      PartialLogicalRebind.mapping (CursorResourceSelection.mapping cursor extra)
        (fun j ↦ (resource delivery hk j).castAdd extra) (dataCapacity + destination) i := by
  by_cases h : dataCapacity + destination ≤ i.val ∧
      i.val < dataCapacity + destination + arity species <;>
    simp [CursorResourceSelection.mapping, certificate, mapping, PartialLogicalRebind.mapping, h]

theorem shadow_outside (fresh : CursorFreshness.Valid ports) (extra : Nat) (i : Fin sourceWidth)
    (outside : ¬(dataCapacity + destination ≤ i.val ∧
      i.val < dataCapacity + destination + arity species)) :
    PartialLogicalShadow.selection
        (CursorResourceSelection.mapping (certificate delivery cursor hk destination fresh) extra)
          i =
      PartialLogicalShadow.selection (CursorResourceSelection.mapping cursor extra) i := by
  simp only [PartialLogicalShadow.selection, lifted_mapping]
  rw [PartialLogicalRebind.outside _ _ _ i outside]

theorem shadow_inside (fresh : CursorFreshness.Valid ports) (extra : Nat) (i : Fin sourceWidth)
    (inside : dataCapacity + destination ≤ i.val ∧
      i.val < dataCapacity + destination + arity species) :
    PartialLogicalShadow.selection
        (CursorResourceSelection.mapping (certificate delivery cursor hk destination fresh) extra)
          i =
      Fin.castAdd sourceWidth ((resource delivery hk
        ⟨i.val - (dataCapacity + destination), by omega⟩).castAdd extra) := by
  simp only [PartialLogicalShadow.selection, lifted_mapping]
  rw [PartialLogicalRebind.inside _ _ _ i inside]

theorem shadow_inside_master (fresh : CursorFreshness.Valid ports) (extra : Nat)
    (i : Fin sourceWidth) (inside : dataCapacity + destination ≤ i.val ∧
      i.val < dataCapacity + destination + arity species) :
    (PartialLogicalShadow.selection
        (CursorResourceSelection.mapping (certificate delivery cursor hk destination fresh) extra)
          i).val =
      CursorResourceSelection.resourceWire delivery cursor fresh extra
        (InventoryPhysicalLayout.blockWires code.k (arity species)
          (⟨i.val - (dataCapacity + destination), by omega⟩, ⟨0, hk⟩)) := by
  rw [shadow_inside delivery cursor hk destination fresh extra i inside,
    CursorResourceSelection.resourceWire_eq]
  simp [resource, CursorResourceSelection.ordered]

theorem shadow_outside_master (fresh : CursorFreshness.Valid ports) (extra : Nat)
    (i : Fin sourceWidth) (outside : ¬(dataCapacity + destination ≤ i.val ∧
      i.val < dataCapacity + destination + arity species)) :
    (PartialLogicalShadow.selection
        (CursorResourceSelection.mapping (certificate delivery cursor hk destination fresh) extra)
          i).val = CursorResourceSelection.sourceWire delivery cursor fresh extra i := by
  rw [shadow_outside delivery cursor hk destination fresh extra i outside,
    CursorResourceSelection.sourceWire_eq]

#verify_clean lifted_mapping
#verify_clean shadow_outside
#verify_clean shadow_inside
#verify_clean shadow_inside_master
#verify_clean shadow_outside_master
#verify_clean resolve_outside
#verify_clean resolved
#verify_clean certificate
#verify_clean generate_complete

end FormalRV.Compile.CursorRebinding
