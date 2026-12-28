import FormalRV.Compile.Register.Cursor.CursorLogicalLayout

/-!
# Initial source mapping from declared data blocks

This module generates the initial canonical source mapping `mapping` from declared data blocks, with
its layout `certificate`. No ancilla is initially allocated. Data coordinates are injective for
every positive code dimension k (`resolved`, `injective`); source-register holes remain unbound and
require no invented physical coordinate.
-/

namespace FormalRV.Compile.InitialLogicalLayout

open FormalRV.QParamQEC.Syntax (CodeBlock)
open AddressedPauliMatrix TranslationValidation
open PreparationExecution (Ports)

def mapping (code : CodeBlock) (dataCapacity sourceWidth : Nat)
    (inventory : List GroundFactor) (family : String) (i : Fin sourceWidth) :
    Option (Fin (code.k * (addresses inventory).length)) :=
  if i.val < dataCapacity then
    InventoryLogicalLayout.coordinate code.k inventory (family, i.val / code.k, i.val % code.k)
  else none

theorem resolved (code : CodeBlock) (dataCapacity sourceWidth : Nat)
    (inventory : List GroundFactor) (ports : Ports)
    (empty : ports.addressing.ancilla = fun _ ↦ none) (positive : 0 < code.k)
    (present : ∀ i < dataCapacity,
      (ports.addressing.dataFamily, i / code.k) ∈ addresses inventory) (i : Fin sourceWidth) :
    CursorLogicalLayout.resolve code dataCapacity inventory ports i.val =
      .ok (mapping code dataCapacity sourceWidth inventory ports.addressing.dataFamily i) := by
  by_cases bound : i.val < dataCapacity
  · have existsCoordinate := InventoryLogicalLayout.coordinate_available code.k inventory
      (ports.addressing.dataFamily, i.val / code.k, i.val % code.k)
    have available := existsCoordinate.mpr ⟨present i.val bound, Nat.mod_lt _ positive⟩
    simp only [CursorLogicalLayout.resolve, PreparationOutput.resolve, bound, ite_true, mapping]
    cases coordinate : InventoryLogicalLayout.coordinate code.k inventory
        (ports.addressing.dataFamily, i.val / code.k, i.val % code.k) with
    | none => simp [coordinate] at available
    | some value => rfl
  · simp [CursorLogicalLayout.resolve, PreparationOutput.resolve, mapping, bound, empty]

theorem injective (code : CodeBlock) (dataCapacity sourceWidth : Nat)
    (inventory : List GroundFactor) (family : String) :
    PartialLogicalLayout.Injective (mapping code dataCapacity sourceWidth inventory family) := by
  intro i j value hi hj
  by_cases bi : i.val < dataCapacity
  · by_cases bj : j.val < dataCapacity
    · simp only [mapping, ite_eq_left bi, ite_eq_left bj] at hi hj
      have same := InventoryLogicalLayout.coordinate_injective code.k inventory _ _ value hi hj
      have quot := congrArg (fun p : PreparationOutput.Port ↦ p.2.1) same
      have rem := congrArg (fun p : PreparationOutput.Port ↦ p.2.2) same
      dsimp only at quot rem
      apply Fin.ext
      calc
        i.val = i.val % code.k + code.k * (i.val / code.k) := (Nat.mod_add_div _ _).symm
        _ = j.val % code.k + code.k * (j.val / code.k) := by rw [quot, rem]
        _ = j.val := Nat.mod_add_div _ _
    · simp [mapping, bj] at hj
  · simp [mapping, bi] at hi

def certificate (code : CodeBlock) (dataCapacity sourceWidth : Nat)
    (inventory : List GroundFactor) (ports : Ports)
    (empty : ports.addressing.ancilla = fun _ ↦ none) (positive : 0 < code.k)
    (present : ∀ i < dataCapacity,
      (ports.addressing.dataFamily, i / code.k) ∈ addresses inventory) :
    CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports :=
  ⟨mapping code dataCapacity sourceWidth inventory ports.addressing.dataFamily,
    resolved code dataCapacity sourceWidth inventory ports empty positive present,
    ⟨injective code dataCapacity sourceWidth inventory ports.addressing.dataFamily⟩⟩

#verify_clean resolved
#verify_clean injective
#verify_clean certificate

end FormalRV.Compile.InitialLogicalLayout
