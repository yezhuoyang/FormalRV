import FormalRV.Compile.Register.Inventory.InventoryLogicalLayout
import FormalRV.Compile.Register.Inventory.InventoryPhysicalLayout

/-! Initial and final quantum registers generated from one declared code, the actual virtual
placement, complete block inventory, and current source bindings. The caller supplies no
encoder matrix, subsystem equivalence, or recovery/trace equation. -/
namespace FormalRV.Compile.InventoryRegister

open AddressedPauliMatrix TranslationValidation
open FormalRV.QParamQEC.Syntax (CodeBlock)

variable {code : CodeBlock} {dataCapacity active width : Nat} {inventory : List GroundFactor}
  {ports : PreparationExecution.Ports} {place : Placement}

abbrev LogicalLayout := InventoryLogicalLayout.Certificate code dataCapacity active inventory ports

def extra (width : Nat) (code : CodeBlock) (inventory : List GroundFactor) : Nat :=
  width - code.n * (addresses inventory).length

theorem capacity (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
    (dataCapacity := dataCapacity) (ports := ports)) :
    active ≤ code.k * (addresses inventory).length + extra width code inventory :=
  c.capacity.trans (Nat.le_add_right _ _)

def selected (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
    (dataCapacity := dataCapacity) (ports := ports)) :
    Fin active → Fin (active +
      (code.k * (addresses inventory).length + extra width code inventory - active)) :=
  finCongr (Nat.add_sub_of_le (capacity (width := width) c)).symm ∘
    Fin.castAdd (extra width code inventory) ∘ c.selection

def subsystem (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
    (dataCapacity := dataCapacity) (ports := ports)) :
    LogicalSubsystem.Certificate (selected (width := width) c) :=
  (LogicalSubsystem.generate (selected (width := width) c)).get
    ((LogicalSubsystem.generate_complete _).mpr
      ((finCongr _).injective.comp ((Fin.castAdd_injective _ _).comp c.injective)))

noncomputable def full
    (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
      (dataCapacity := dataCapacity) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) :=
  BlockEncoding.reindex
    (InventoryPhysicalLayout.full width code.n code.k place inventory h block.block)
    (Equiv.refl _) (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (capacity (width := width) c))))

noncomputable def observation
    (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
      (dataCapacity := dataCapacity) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) :=
  (subsystem (width := width) c).observation (full c h block)

noncomputable def initial
    (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
      (dataCapacity := dataCapacity) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) :=
  (subsystem (width := width) c).initial (full c h block)

theorem initial_recovers
    (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
      (dataCapacity := dataCapacity) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (ρ : Matrix (Fin (2 ^ active)) (Fin (2 ^ active)) ℂ) :
    (observation c h block).run (EncodingIsometry.encodeDensity (initial c h block) ρ) = ρ :=
  (subsystem (width := width) c).initial_recovers (full c h block) ρ

theorem initial_codespace
    (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
      (dataCapacity := dataCapacity) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code)
    (ρ : Matrix (Fin (2 ^ active)) (Fin (2 ^ active)) ℂ) :
    ∀ A ∈ (full c h block).checks,
      A * EncodingIsometry.encodeDensity (initial c h block) ρ =
        EncodingIsometry.encodeDensity (initial c h block) ρ ∧
      EncodingIsometry.encodeDensity (initial c h block) ρ * A.conjTranspose =
        EncodingIsometry.encodeDensity (initial c h block) ρ :=
  (subsystem (width := width) c).initial_codespace (full c h block) ρ

theorem trace
    (c : LogicalLayout (code := code) (active := active) (inventory := inventory)
      (dataCapacity := dataCapacity) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ρ : Density width)
    (hs : ∀ A ∈ (full c h block).checks, A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    Matrix.trace ((observation c h block).run ρ) = Matrix.trace ρ :=
  (subsystem (width := width) c).trace (full c h block) ρ hs

#verify_clean subsystem
#verify_clean full
#verify_clean initial_recovers
#verify_clean initial_codespace
#verify_clean trace

end FormalRV.Compile.InventoryRegister
