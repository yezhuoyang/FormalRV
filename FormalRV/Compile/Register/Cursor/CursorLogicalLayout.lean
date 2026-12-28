import FormalRV.Compile.Register.Inventory.InventoryLogicalLayout
import FormalRV.Compile.Register.Partial.PartialLogicalLayout

/-!
# Partial logical layouts of source bindings

This module defines partial logical layouts for actual source bindings: `resolve` locates a source
wire and `generate` builds a layout `Certificate`. An absent source ancilla stays unbound
(`resolve_unbound`, `Certificate.unbound`). A bound port referring to a missing block or invalid
logical slot is an error, not an unbound slot and not a default physical coordinate
(`resolve_bound`, `Certificate.bound`).
-/

namespace FormalRV.Compile.CursorLogicalLayout

open AddressedPauliMatrix TranslationValidation
open FormalRV.QParamQEC.Syntax (CodeBlock)

def resolve (code : CodeBlock) (dataCapacity : Nat) (inventory : List GroundFactor)
    (ports : PreparationExecution.Ports) (wire : Nat) :
    Except String (Option (Fin (code.k * (addresses inventory).length))) :=
  match PreparationOutput.resolve code dataCapacity ports wire with
  | none => .ok none
  | some port => match InventoryLogicalLayout.coordinate code.k inventory port with
    | none => .error "cursor layout: bound port has no valid inventory coordinate"
    | some i => .ok (some i)

theorem resolve_unbound (code : CodeBlock) (dataCapacity : Nat) (inventory : List GroundFactor)
    (ports : PreparationExecution.Ports) (wire : Nat) :
    resolve code dataCapacity inventory ports wire = .ok none ↔
      PreparationOutput.resolve code dataCapacity ports wire = none := by
  unfold resolve
  split <;> simp_all
  split <;> simp_all

theorem resolve_bound (code : CodeBlock) (dataCapacity : Nat) (inventory : List GroundFactor)
    (ports : PreparationExecution.Ports) (wire : Nat)
    (i : Fin (code.k * (addresses inventory).length)) :
    resolve code dataCapacity inventory ports wire = .ok (some i) ↔
      ∃ port, PreparationOutput.resolve code dataCapacity ports wire = some port ∧
        InventoryLogicalLayout.coordinate code.k inventory port = some i := by
  unfold resolve
  split <;> simp_all
  split <;> simp_all

structure Certificate (code : CodeBlock) (dataCapacity sourceWidth : Nat)
    (inventory : List GroundFactor) (ports : PreparationExecution.Ports) where
  mapping : Fin sourceWidth → Option (Fin (code.k * (addresses inventory).length))
  resolved : ∀ i, resolve code dataCapacity inventory ports i.val = .ok (mapping i)
  layout : PartialLogicalLayout.Certificate mapping

def generate (code : CodeBlock) (dataCapacity sourceWidth : Nat)
    (inventory : List GroundFactor) (ports : PreparationExecution.Ports) :
    Except String (Certificate code dataCapacity sourceWidth inventory ports) :=
  if hr : ∀ i : Fin sourceWidth,
      (resolve code dataCapacity inventory ports i.val).toOption.isSome = true then
    let mapping := fun i : Fin sourceWidth ↦
      (resolve code dataCapacity inventory ports i.val).toOption.get (hr i)
    match hl : PartialLogicalLayout.generate mapping with
    | none => .error "cursor layout: aliased active source ports"
    | some layout => .ok ⟨mapping, fun i ↦ by
        have he := Option.some_get (hr i)
        cases hi : resolve code dataCapacity inventory ports i.val with
        | error message =>
          have hh := hr i
          simp [hi, Except.toOption] at hh
        | ok value =>
          apply congrArg Except.ok
          exact (Option.some.inj (he.trans (by rw [hi]; rfl))).symm, layout⟩
  else .error "cursor layout: invalid bound source port"

variable {code : CodeBlock}

theorem Certificate.unbound
    (c : Certificate code dataCapacity sourceWidth inventory ports) (i : Fin sourceWidth) :
    c.mapping i = none ↔ PreparationOutput.resolve code dataCapacity ports i.val = none := by
  rw [← resolve_unbound code dataCapacity inventory ports i.val, c.resolved i]
  simp

theorem Certificate.bound
    (c : Certificate code dataCapacity sourceWidth inventory ports) (i : Fin sourceWidth)
    (wire : Fin (code.k * (addresses inventory).length)) (h : c.mapping i = some wire) :
    ∃ port, PreparationOutput.resolve code dataCapacity ports i.val = some port ∧
      InventoryLogicalLayout.coordinate code.k inventory port = some wire :=
  (resolve_bound _ _ _ _ _ _).mp ((c.resolved i).trans (congrArg Except.ok h))

#verify_clean resolve_unbound
#verify_clean resolve_bound
#verify_clean generate
#verify_clean Certificate.unbound
#verify_clean Certificate.bound

end FormalRV.Compile.CursorLogicalLayout
