import FormalRV.Compile.Execution.ExecutionEncoding

/-!
# Canonical input receipt for the declared source register

The declared source register is part of the input contract, including wires absent from the executed
body. This finite receipt (`check`, `certify`, `Certificate`) checks the complete declared data
interval, its physical block inventory, and the canonical logical X/Z action of every data wire
(`Certificate.header_bounds`, `Certificate.physical_layout`, `Certificate.data_block_present`,
`Certificate.canonical_wire`, `Certificate.data_action`). Padding and the data offset remain
explicit; no completeness claim about arbitrary physical codespace states is required.
-/

namespace FormalRV.Compile.CanonicalInput

open FormalRV.QParamQEC.Syntax (CodeBlock SourceFile)
open FormalRV.PPM.Prog (PKind)
open TranslationValidation (Environment GroundFactor)
open AddressedPauliMatrix (Placement address addresses layoutValid)
open EncodingIsometry (encoder)
open SignedPauliMatrix (signedMatrix)
open ExactCodeEncoder (logicalWord)

def dataFactor (code : CodeBlock) (environment : Environment) (i : Nat) (kind : PKind) :
    GroundFactor :=
  (environment.dataFamily, (environment.dataOffset + i) / code.k,
    (environment.dataOffset + i) % code.k, kind)

def checkWire (code : CodeBlock) (environment : Environment) (place : Placement)
    (inventory : List GroundFactor) (w : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (i : Nat) : Bool :=
  decide (address (dataFactor code environment i .x) ∈ addresses inventory ∧
    w.logicalWire (dataFactor code environment i .x) = environment.dataOffset + i) &&
    ExecutionEncoding.checkProduct code place w [dataFactor code environment i .x] &&
    ExecutionEncoding.checkProduct code place w [dataFactor code environment i .z]

def check (source : SourceFile) (code : CodeBlock) (environment : Environment)
    (dataCapacity : Nat) (place : Placement) (inventory : List GroundFactor)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) : Bool :=
  match source.progQubits with
  | none => false
  | some width =>
      decide (0 < code.k ∧ environment.dataOffset + width.eval environment.vars environment.arrays ≤
        dataCapacity ∧ dataCapacity ≤ logicalWidth) &&
      layoutValid physicalWidth code.n place inventory &&
      (List.range (width.eval environment.vars environment.arrays)).all
        (checkWire code environment place inventory w)

structure Certificate (source : SourceFile) (code : CodeBlock) (environment : Environment)
    (physicalWidth logicalWidth dataCapacity : Nat) (place : Placement)
    (inventory : List GroundFactor)
    (witness : ExecutionEncoding.Witness physicalWidth logicalWidth) : Type where
  accepted : check source code environment dataCapacity place inventory witness = true

def certify (source : SourceFile) (code : CodeBlock) (environment : Environment)
    (dataCapacity : Nat) (place : Placement) (inventory : List GroundFactor)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) :
    Option (Certificate source code environment physicalWidth logicalWidth dataCapacity place
      inventory w) :=
  if h : check source code environment dataCapacity place inventory w = true then some ⟨h⟩
  else none

variable {code : CodeBlock}

theorem Certificate.header (c : Certificate source code environment physicalWidth logicalWidth
    dataCapacity place inventory w) : ∃ width, source.progQubits = some width := by
  cases hw : source.progQubits with
  | none => simpa [check, hw] using c.accepted
  | some width => exact ⟨width, rfl⟩

theorem Certificate.parts (c : Certificate source code environment physicalWidth logicalWidth
    dataCapacity place inventory w) (hwidth : source.progQubits = some width) :
    (0 < code.k ∧ environment.dataOffset + width.eval environment.vars environment.arrays ≤
      dataCapacity ∧ dataCapacity ≤ logicalWidth) ∧
    layoutValid physicalWidth code.n place inventory = true ∧
    (List.range (width.eval environment.vars environment.arrays)).all
      (checkWire code environment place inventory w) = true := by
  have h := c.accepted
  simpa only [check, hwidth, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem Certificate.header_bounds
    (c : Certificate source code environment physicalWidth logicalWidth
    dataCapacity place inventory w) (hwidth : source.progQubits = some width) :
    0 < code.k ∧ environment.dataOffset + width.eval environment.vars environment.arrays ≤
      dataCapacity ∧ dataCapacity ≤ logicalWidth :=
  (c.parts hwidth).1

theorem Certificate.physical_layout
    (c : Certificate source code environment physicalWidth logicalWidth
    dataCapacity place inventory w) : layoutValid physicalWidth code.n place inventory = true := by
  obtain ⟨width, hw⟩ := c.header
  exact (c.parts hw).2.1

theorem Certificate.wire_checked (c : Certificate source code environment physicalWidth logicalWidth
    dataCapacity place inventory w) (hwidth : source.progQubits = some width)
    (hi : i < width.eval environment.vars environment.arrays) :
    checkWire code environment place inventory w i = true :=
  List.all_eq_true.mp (c.parts hwidth).2.2 i (List.mem_range.mpr hi)

theorem Certificate.wire_parts (c : Certificate source code environment physicalWidth logicalWidth
    dataCapacity place inventory w) (hwidth : source.progQubits = some width)
    (hi : i < width.eval environment.vars environment.arrays) :
    (address (dataFactor code environment i .x) ∈ addresses inventory ∧
      w.logicalWire (dataFactor code environment i .x) = environment.dataOffset + i) ∧
    ExecutionEncoding.checkProduct code place w [dataFactor code environment i .x] = true ∧
    ExecutionEncoding.checkProduct code place w [dataFactor code environment i .z] = true := by
  simpa only [checkWire, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using
    c.wire_checked hwidth hi

theorem Certificate.data_block_present
    (c : Certificate source code environment physicalWidth logicalWidth dataCapacity place
    inventory w)
    (hwidth : source.progQubits = some width)
    (hi : i < width.eval environment.vars environment.arrays) :
    (environment.dataFamily, (environment.dataOffset + i) / code.k) ∈ addresses inventory :=
  (c.wire_parts hwidth hi).1.1

theorem Certificate.canonical_wire
    (c : Certificate source code environment physicalWidth logicalWidth dataCapacity place
    inventory w)
    (hwidth : source.progQubits = some width)
    (hi : i < width.eval environment.vars environment.arrays)
    (kind : PKind) : w.logicalWire (dataFactor code environment i kind) =
    environment.dataOffset + i :=
  (c.wire_parts hwidth hi).1.2

theorem Certificate.data_wire_bounds
    (c : Certificate source code environment physicalWidth logicalWidth dataCapacity place
    inventory w)
    (hwidth : source.progQubits = some width)
    (hi : i < width.eval environment.vars environment.arrays) :
    (∀ j, j < code.n → place (environment.dataFamily,
      (environment.dataOffset + i) / code.k) j < physicalWidth) :=
  (AddressedPauliMatrix.layoutValid_local physicalWidth code.n place inventory c.physical_layout _
    (c.data_block_present hwidth hi)).2

/-- Both sides of the exact X/Z action are checked even when the program never uses this wire. -/
theorem Certificate.data_action
    (c : Certificate source code environment physicalWidth logicalWidth dataCapacity place inventory w)
    (hwidth : source.progQubits = some width) (hi : i < width.eval environment.vars environment.arrays)
    (hkind : kind = PKind.x ∨ kind = PKind.z) :
    ((AddressedExecution.model physicalWidth place).factor code (dataFactor code environment i kind) *
      encoder w.address = encoder w.address *
        signedMatrix logicalWidth (logicalWord logicalWidth kind (environment.dataOffset + i))) ∧
    ((encoder w.address).conjTranspose *
      (AddressedExecution.model physicalWidth place).factor code (dataFactor code environment i kind) =
        signedMatrix logicalWidth (logicalWord logicalWidth kind (environment.dataOffset + i)) *
          (encoder w.address).conjTranspose) := by
  have hc : ExecutionEncoding.checkProduct code place w [dataFactor code environment i kind] = true := by
    rcases hkind with rfl | rfl
    · exact (c.wire_parts hwidth hi).2.1
    · exact (c.wire_parts hwidth hi).2.2
  have h := ExecutionEncoding.checkProduct_sound code place w _ hc
  simpa only [TranslationValidation.OperatorModel.product, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, one_mul, ExecutionEncoding.logicalModel,
    c.canonical_wire hwidth hi kind] using! h

#verify_clean Certificate.header
#verify_clean Certificate.header_bounds
#verify_clean Certificate.physical_layout
#verify_clean Certificate.wire_checked
#verify_clean Certificate.data_block_present
#verify_clean Certificate.canonical_wire
#verify_clean Certificate.data_wire_bounds
#verify_clean Certificate.data_action

end FormalRV.Compile.CanonicalInput
