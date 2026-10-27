import FormalRV.Compile.Register.Cursor.CursorRebinding
import FormalRV.Compile.Register.Disjoint.DisjointRebindingChart

/-!
# Rebinding chart of the source destination and resource ports

This module identifies the actual contiguous source destination (`sourcePort`, `sourcePort_injective`) and
slot-zero resource ports (`resourcePort`) with the general after-preparation chart (`selection`). Source
bounds and freshness are finite syntactic premises.
-/

namespace FormalRV.Compile.CursorRebindingChart

open AddressedPauliMatrix TranslationValidation PreparationExecution
open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax

variable {code : CodeBlock} {width dataCapacity sourceWidth : Nat} {place : Placement}
  {inventory : List GroundFactor} {species : MagicSpecies} {ports : Ports}
  (delivery : PreparationDeliveryLayout.check code width place inventory species
    ports.family (ports.band species) = true)
  (cursor : CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports)
  (fresh : CursorFreshness.Valid ports) (hk : 0 < code.k) (destination : Nat)
  (bounds : dataCapacity + destination + arity species ≤ sourceWidth)

def sourcePort (j : Fin (arity species)) : Fin sourceWidth :=
  ⟨dataCapacity + destination + j.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) bounds⟩

theorem sourcePort_injective : Function.Injective (sourcePort destination bounds) := by
  intro i j hi
  apply Fin.ext
  have he := congrArg Fin.val hi
  dsimp only [sourcePort] at he
  exact Nat.add_left_cancel he

def resourcePort (j : Fin (arity species)) : Fin (code.k * arity species) :=
  InventoryPhysicalLayout.blockWires code.k (arity species) (j, ⟨0, hk⟩)

theorem selection (extra : Nat) :
    PartialLogicalShadow.selection
        (CursorResourceSelection.mapping
          (CursorRebinding.certificate delivery cursor hk destination fresh) extra) =
      DisjointRebindingChart.selection
        (PartialLogicalShadow.selection (CursorResourceSelection.mapping cursor extra))
        (fun j ↦ (CursorResourceSelection.resource delivery extra j).castAdd sourceWidth)
        (sourcePort destination bounds) (resourcePort hk) := by
  funext i
  by_cases inside : dataCapacity + destination ≤ i.val ∧
      i.val < dataCapacity + destination + arity species
  · let j : Fin (arity species) := ⟨i.val - (dataCapacity + destination), by omega⟩
    have hi : sourcePort destination bounds j = i := by
      apply Fin.ext
      dsimp [sourcePort, j]
      omega
    rw [← hi, DisjointRebindingChart.selection_at _ _ _ _
      (sourcePort_injective destination bounds) j]
    rw [CursorRebinding.shadow_inside delivery cursor hk destination fresh extra]
    · simp [CursorRebinding.resource, CursorResourceSelection.resource,
        CursorResourceSelection.ordered, resourcePort, sourcePort]
    · dsimp [sourcePort]
      have hj := j.isLt
      omega
  · rw [CursorRebinding.shadow_outside delivery cursor hk destination fresh extra i inside]
    rw [DisjointRebindingChart.selection_outside]
    intro he
    obtain ⟨j, hj⟩ := he
    have hv := congrArg Fin.val hj
    dsimp only [sourcePort] at hv
    have hb := j.isLt
    omega

#verify_clean sourcePort_injective
#verify_clean selection

end FormalRV.Compile.CursorRebindingChart
