import FormalRV.Compile.Register.Cursor.CursorLogicalLayout
import FormalRV.Compile.Register.Partial.PartialLogicalObservation
import FormalRV.Compile.Register.Inventory.InventoryRegisterChecks
import FormalRV.Compile.Preparation.PreparationPositivity

/-!
# Quantum register from the cursor's source bindings

The actual cursor's partial source bindings and the checked physical inventory determine one quantum register:
a `Cursor` is a logical layout certificate, with its `mapping` and `layout`, and `full`, `observation` and
`initial` build the register, its observation and its initial encoding. Unbound source slots are explicitly
initialized to zero. The recovery, codespace and trace laws (`initial_recovers`, `initial_globalSpace`,
`trace`, `positive`, `initial_positive`) concern the interpreter's declared signed parent checks.
-/

namespace FormalRV.Compile.CursorRegister

open AddressedPauliMatrix TranslationValidation EncodingIsometry
open FormalRV.QParamQEC.Syntax (CodeBlock)
open scoped ComplexOrder

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {ports : PreparationExecution.Ports} {place : Placement}

abbrev Cursor := CursorLogicalLayout.Certificate code dataCapacity sourceWidth inventory ports

def mapping (c : Cursor (code := code) (dataCapacity := dataCapacity)
    (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports)) :=
  fun i ↦ (c.mapping i).map (Fin.castAdd (width - code.n * (addresses inventory).length))

def layout (c : Cursor (code := code) (dataCapacity := dataCapacity)
    (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports)) :
    PartialLogicalLayout.Certificate (mapping (width := width) c) :=
  c.layout.map (Fin.castAddEmb _)

theorem support (c : Cursor (code := code) (dataCapacity := dataCapacity)
    (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports)) :
    PartialLogicalLayout.support (mapping (width := width) c) =
      PartialLogicalLayout.support c.mapping :=
  PartialLogicalLayout.support_map c.mapping (Fin.castAddEmb _)

noncomputable def full (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) :=
  InventoryPhysicalLayout.full width code.n code.k place inventory h block.block

noncomputable def observation
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) :=
  PartialLogicalObservation.observation (layout c) (full h block)

noncomputable def initial
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) :=
  PartialLogicalObservation.initial (layout c) (full h block)

theorem initial_recovers
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (ρ : Density (PartialLogicalLayout.support (mapping (width := width) c)).length) :
    (observation c h block).run (encodeDensity (initial c h block) ρ) =
      encodeDensity (PartialLogicalObservation.inclusion (mapping (width := width) c)) ρ :=
  PartialLogicalObservation.initial_recovers (layout c) (full h block) ρ

theorem initial_globalSpace
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (ρ : Density (PartialLogicalLayout.support (mapping (width := width) c)).length) :
    AddressedExecution.GlobalSpace code width place inventory
      (encodeDensity (initial c h block) ρ) := by
  have hs := PartialLogicalObservation.initial_codespace (layout c) (full h block) ρ
  have hr := EncodedActiveReset.reconstruct (full h block) _ hs
  unfold initial
  rw [← hr]
  exact InventoryRegisterActions.encoded_globalSpace block width place inventory h _

theorem trace
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ρ : Density width)
    (hs : AddressedExecution.GlobalSpace code width place inventory ρ) :
    Matrix.trace ((observation c h block).run ρ) = Matrix.trace ρ := by
  apply PartialLogicalObservation.trace
  intro A hA
  have ha := InventoryRegisterChecks.checks_declared block width place inventory h A hA
  have hh := (InventoryRegisterActions.parent_actions block width place inventory h A ha).2
  simpa only [hh] using! hs A ha

theorem positive
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ρ : Density width) (hρ : ρ.PosSemidef) :
    ((observation c h block).run ρ).PosSemidef :=
  PreparationPositivity.kraus_positive _ ρ hρ

theorem initial_positive
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (ρ : Density (PartialLogicalLayout.support (mapping (width := width) c)).length)
    (hρ : ρ.PosSemidef) : (encodeDensity (initial c h block) ρ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

#verify_clean layout
#verify_clean support
#verify_clean initial_recovers
#verify_clean initial_globalSpace
#verify_clean trace
#verify_clean positive
#verify_clean initial_positive

end FormalRV.Compile.CursorRegister
