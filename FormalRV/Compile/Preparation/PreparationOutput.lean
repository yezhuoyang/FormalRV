import FormalRV.Compile.Execution.ObservedPreparationExecution
import FormalRV.Compile.Execution.ExecutionEncoding

/-!
# Final output observation of every modeled wire

Final observations must describe every modeled output wire, including wires never measured.
`resolve` gives data wires their fixed logical indices and ancilla wires the final, most recent port
bindings (`resolve_data`, `resolve_ancilla`, `resolve_bound`). The finite address check
(`checkPort`, `checkWire`, `check`) is separate from the exact complex Kraus equations of a
`Certificate`, which relate the actual declared `physical` X/Z representatives to `canonical`
logical words (`Certificate.left_natural`, `Certificate.right_natural`, `Certificate.measurement`,
`Certificate.conjugation`). No caller-supplied source quantum model enters this receipt. Trace
preservation is the separate Gram-certificate obligation of the physical execution endpoint.
-/

namespace FormalRV.Compile.PreparationOutput

open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.PPM.Prog (PKind)
open TranslationValidation (GroundFactor)
open PreparationExecution (Ports)
open ObservedPreparationExecution (Kraus)
open AddressedPauliMatrix (Placement Density address addresses layoutValid)
open CodeInterpretation (selectedLogical)
open SignedPauliMatrix (signedMatrix)
open ExactCodeEncoder (logicalWord)

abbrev Port := String × Nat × Nat

def factor (port : Port) (kind : PKind) : GroundFactor :=
  (port.1, port.2.1, port.2.2, kind)

/-- The logical wire number is absolute within the modeled register, including data padding. -/
def resolve (code : CodeBlock) (dataCapacity : Nat) (ports : Ports) (wire : Nat) : Option Port :=
  if wire < dataCapacity then
    some (ports.addressing.dataFamily, wire / code.k, wire % code.k)
  else ports.addressing.ancilla (wire - dataCapacity)

theorem resolve_data (code : CodeBlock) (dataCapacity : Nat) (ports : Ports) (wire : Nat)
    (h : wire < dataCapacity) :
    resolve code dataCapacity ports wire =
      some (ports.addressing.dataFamily, wire / code.k, wire % code.k) := by
  simp [resolve, h]

theorem resolve_ancilla (code : CodeBlock) (dataCapacity : Nat) (ports : Ports) (wire : Nat) :
    resolve code dataCapacity ports (dataCapacity + wire) = ports.addressing.ancilla wire := by
  simp [resolve]

/-- Rebinding a source port changes its final physical output address, even if it is unused. -/
theorem resolve_bound (code : CodeBlock) (dataCapacity : Nat) (ports : Ports)
    (species : FormalRV.QParamPPM.MagicSpecies) (source offset : Nat)
    (h : offset < PreparationExecution.arity species) :
    resolve code dataCapacity (ports.bind species source) (dataCapacity + (source + offset)) =
      some (ports.family, ports.next + offset, 0) := by
  rw [resolve_ancilla, Ports.bind_port ports species source offset h]

def checkPort (code : CodeBlock) (inventory : List GroundFactor) (port : Port) : Bool :=
  decide (port.2.2 < code.k ∧ address (factor port .x) ∈ addresses inventory) &&
    (selectedLogical code .x port.2.2).isSome && (selectedLogical code .z port.2.2).isSome

def checkWire (code : CodeBlock) (dataCapacity : Nat) (inventory : List GroundFactor)
    (ports : Ports) (wire : Nat) : Bool :=
  ((resolve code dataCapacity ports wire).map (checkPort code inventory)).getD false

def check (code : CodeBlock) (width logicalWidth dataCapacity : Nat) (place : Placement)
    (inventory : List GroundFactor) (ports : Ports) : Bool :=
  decide (0 < code.k ∧ dataCapacity ≤ logicalWidth) &&
    layoutValid width code.n place inventory &&
    (List.range logicalWidth).all (checkWire code dataCapacity inventory ports)

noncomputable def physical (code : CodeBlock) (width : Nat) (place : Placement)
    (port : Port) (kind : PKind) : Density width :=
  (AddressedExecution.model width place).factor code (factor port kind)

noncomputable def canonical (logicalWidth : Nat) (wire : Fin logicalWidth) (kind : PKind) :
    Density logicalWidth := signedMatrix logicalWidth (logicalWord logicalWidth kind wire.val)

/-- Finite operator evidence is indexed by the actual resolved output port, not a free layout. -/
structure Certificate (code : CodeBlock) (width logicalWidth dataCapacity : Nat) (place : Placement)
    (inventory : List GroundFactor) (ports : Ports)
    (observation : Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth))) : Type where
  accepted : check code width logicalWidth dataCapacity place inventory ports = true
  action : ∀ (wire : Fin logicalWidth) (port : Port),
    resolve code dataCapacity ports wire.val = some port →
    ∀ kind, kind = PKind.x ∨ kind = PKind.z → ∀ a,
      observation.operator a * physical code width place port kind =
        canonical logicalWidth wire kind * observation.operator a ∧
      physical code width place port kind * (observation.operator a).conjTranspose =
        (observation.operator a).conjTranspose * canonical logicalWidth wire kind

variable {code : CodeBlock} {width logicalWidth dataCapacity : Nat} {place : Placement}
  {inventory : List GroundFactor} {ports : Ports}
  {observation : Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth))}

theorem Certificate.parts
    (c : Certificate code width logicalWidth dataCapacity place inventory ports observation) :
    (0 < code.k ∧ dataCapacity ≤ logicalWidth) ∧
      layoutValid width code.n place inventory = true ∧
      (List.range logicalWidth).all (checkWire code dataCapacity inventory ports) = true := by
  simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using c.accepted

theorem Certificate.resolved
    (c : Certificate code width logicalWidth dataCapacity place inventory ports observation)
    (wire : Fin logicalWidth) :
    ∃ port, resolve code dataCapacity ports wire.val = some port ∧ port.2.2 < code.k ∧
      address (factor port .x) ∈ addresses inventory ∧
      (selectedLogical code .x port.2.2).isSome = true ∧
      (selectedLogical code .z port.2.2).isSome = true := by
  have h := List.all_eq_true.mp c.parts.2.2 wire.val (List.mem_range.mpr wire.isLt)
  cases hr : resolve code dataCapacity ports wire.val with
  | none => simp [checkWire, hr] at h
  | some port =>
      refine ⟨port, rfl, ?_⟩
      simpa only [checkWire, hr, Option.map_some, Option.getD_some, checkPort,
        Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem Certificate.port_bounds
    (c : Certificate code width logicalWidth dataCapacity place inventory ports observation)
    (wire : Fin logicalWidth) (port : Port)
    (h : resolve code dataCapacity ports wire.val = some port) :
    port.2.2 < code.k ∧ ∀ localWire, localWire < code.n →
      place (port.1, port.2.1) localWire < width := by
  obtain ⟨actual, ha, hl, hp, _⟩ := c.resolved wire
  cases Option.some.inj (ha.symm.trans h)
  exact ⟨hl, (AddressedPauliMatrix.layoutValid_local width code.n place inventory
    c.parts.2.1 _ hp).2⟩

/-- Left observable action commutes with observation on every physical input operator. -/
theorem Certificate.left_natural
    (c : Certificate code width logicalWidth dataCapacity place inventory ports observation)
    (wire : Fin logicalWidth) (port : Port)
    (h : resolve code dataCapacity ports wire.val = some port)
    (kind : PKind) (hk : kind = PKind.x ∨ kind = PKind.z) (ρ : Density width) :
    observation.run (physical code width place port kind * ρ) =
      canonical logicalWidth wire kind * observation.run ρ := by
  simpa only [Matrix.mul_one] using observation.sandwich
    (physical code width place port kind) 1 (canonical logicalWidth wire kind) 1
    (fun a ↦ (c.action wire port h kind hk a).1) (fun _ ↦ by simp) ρ

theorem Certificate.right_natural
    (c : Certificate code width logicalWidth dataCapacity place inventory ports observation)
    (wire : Fin logicalWidth) (port : Port)
    (h : resolve code dataCapacity ports wire.val = some port)
    (kind : PKind) (hk : kind = PKind.x ∨ kind = PKind.z) (ρ : Density width) :
    observation.run (ρ * physical code width place port kind) =
      observation.run ρ * canonical logicalWidth wire kind := by
  simpa only [Matrix.one_mul] using observation.sandwich 1
    (physical code width place port kind) 1 (canonical logicalWidth wire kind)
    (fun _ ↦ by simp) (fun a ↦ (c.action wire port h kind hk a).2) ρ

theorem Certificate.measurement
    (c : Certificate code width logicalWidth dataCapacity place inventory ports observation)
    (wire : Fin logicalWidth) (port : Port)
    (h : resolve code dataCapacity ports wire.val = some port)
    (kind : PKind) (hk : kind = PKind.x ∨ kind = PKind.z) (ρ : Density width) (outcome : Bool) :
    observation.run (FormalRV.PauliRotation.projHalf (physical code width place port kind) outcome *
      ρ * FormalRV.PauliRotation.projHalf (physical code width place port kind) outcome) =
      FormalRV.PauliRotation.projHalf (canonical logicalWidth wire kind) outcome *
      observation.run ρ *
        FormalRV.PauliRotation.projHalf (canonical logicalWidth wire kind) outcome :=
  observation.measurement _ _ (fun a ↦ (c.action wire port h kind hk a).1)
    (fun a ↦ (c.action wire port h kind hk a).2) ρ outcome

theorem Certificate.conjugation
    (c : Certificate code width logicalWidth dataCapacity place inventory ports observation)
    (wire : Fin logicalWidth) (port : Port)
    (h : resolve code dataCapacity ports wire.val = some port)
    (kind : PKind) (hk : kind = PKind.x ∨ kind = PKind.z) (ρ : Density width) :
    observation.run (physical code width place port kind * ρ *
      (physical code width place port kind).conjTranspose) =
      canonical logicalWidth wire kind * observation.run ρ *
        (canonical logicalWidth wire kind).conjTranspose :=
  observation.conjugation _ _ (fun a ↦ (c.action wire port h kind hk a).1) ρ

#verify_clean resolve_data
#verify_clean resolve_ancilla
#verify_clean resolve_bound
#verify_clean Certificate.parts
#verify_clean Certificate.resolved
#verify_clean Certificate.port_bounds
#verify_clean Certificate.left_natural
#verify_clean Certificate.right_natural
#verify_clean Certificate.measurement
#verify_clean Certificate.conjugation

end FormalRV.Compile.PreparationOutput
