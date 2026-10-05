import FormalRV.Compile.Execution.CanonicalInput
import FormalRV.Examples.CompilerExport.CanonicalSourceControls

/-! The source header protects unused input qubits as well as wires reached by a source leaf. -/

namespace FormalRV.Examples.CompilerExport.CanonicalInputControls

open FormalRV.QParamQEC.Syntax (CodeBlock SourceFile)
open FormalRV.Compile
open CanonicalSourceControls (code place inventory identityEncoding swappedEncoding)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def source (width : Nat) : SourceFile :=
  { params := [], gadgets := [], progQubits := some (.lit width), progBits := some (.lit 0)
    progBody := some .nop, codeDecl := none, witnessDecl := none, codes := [] }

def emptyEncoding : ExecutionEncoding.Witness 0 0 where
  orbitCount := 1
  address pair := pair.2
  logicalBase _ := 0

/-- Empty execution alone does not establish the declared input register's dimension. -/
theorem old_body_check_omits_register :
    ExecutionEncoding.check code place [] {} .skip emptyEncoding = true ∧
    CanonicalSourceExecution.check code {} emptyEncoding 0 .skip = true := by decide +kernel

theorem declared_unused_inputs_cannot_disappear :
    CanonicalInput.check (source 2) code {} 0 place [] emptyEncoding = false := by decide +kernel

theorem complete_unused_input_accepted :
    CanonicalInput.check (source 2) code {} 2 place inventory identityEncoding = true := by
  decide +kernel

def receipt : CanonicalInput.Certificate (source 2) code {} 2 2 2 place inventory identityEncoding :=
  ⟨complete_unused_input_accepted⟩

/-- A canonical leaf check has no observations in a no-op, but the new input check still checks X/Z. -/
theorem unused_swap_was_invisible :
    ExecutionEncoding.check code place inventory {} .skip swappedEncoding = true ∧
    CanonicalSourceExecution.check code {} swappedEncoding 2 .skip = true := by decide +kernel

theorem unused_swap_refused :
    CanonicalInput.check (source 2) code {} 2 place inventory swappedEncoding = false := by
  decide +kernel

def wrongAction : ExecutionEncoding.Witness 2 2 :=
  { identityEncoding with address := swappedEncoding.address }

/-- Correct index labels cannot compensate for the wrong action of the actual encoder matrix. -/
theorem unused_wrong_action_refused :
    CanonicalInput.check (source 2) code {} 2 place inventory wrongAction = false := by decide +kernel

theorem missing_unused_block_refused :
    CanonicalInput.check (source 2) code {} 2 place (inventory.take 1) identityEncoding = false := by
  decide +kernel

theorem aliased_unused_physical_blocks_refused :
    CanonicalInput.check (source 2) code {} 2 (fun _ _ ↦ 0) inventory identityEncoding = false := by
  decide +kernel

def narrowPhysical : ExecutionEncoding.Witness 1 2 where
  orbitCount := 1
  address _ := 0
  logicalBase address := address.2

theorem insufficient_physical_width_refused :
    CanonicalInput.check (source 2) code {} 2 place inventory narrowPhysical = false := by
  decide +kernel

theorem absent_source_header_refused :
    CanonicalInput.check { source 2 with progQubits := none } code {} 2 place inventory
      identityEncoding = false := by decide +kernel

theorem data_offset_counted_in_capacity :
    CanonicalInput.check (source 2) code { dataOffset := 1 } 2 place inventory identityEncoding =
      false := by decide +kernel

def rateTwo : CodeBlock :=
  { name := "RateTwo", n := 2, k := 2, d := 1, stabs := []
    logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [1])], logZ := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0]), (FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [1])] }

def rateTwoEncoding : ExecutionEncoding.Witness 2 2 where
  orbitCount := 1
  address pair := pair.2
  logicalBase address := 2 * address.2

theorem explicit_high_rate_padding_accepted :
    CanonicalInput.check (source 1) rateTwo {} 2 (fun address i ↦ 2 * address.2 + i)
      [("LogicData", 0, 0, .z)] rateTwoEncoding = true := by decide +kernel

theorem unused_second_wire_has_canonical_action :
    (AddressedExecution.model 2 place).factor code (CanonicalInput.dataFactor code {} 1 .z) *
      EncodingIsometry.encoder identityEncoding.address =
        EncodingIsometry.encoder identityEncoding.address *
          SignedPauliMatrix.signedMatrix 2 (ExactCodeEncoder.logicalWord 2 .z 1) :=
  (receipt.data_action (width := .lit 2) rfl (i := 1) (by decide) (kind := .z) (Or.inr rfl)).1

#verify_clean old_body_check_omits_register
#verify_clean declared_unused_inputs_cannot_disappear
#verify_clean complete_unused_input_accepted
#verify_clean unused_swap_was_invisible
#verify_clean unused_swap_refused
#verify_clean unused_wrong_action_refused
#verify_clean missing_unused_block_refused
#verify_clean aliased_unused_physical_blocks_refused
#verify_clean insufficient_physical_width_refused
#verify_clean absent_source_header_refused
#verify_clean data_offset_counted_in_capacity
#verify_clean explicit_high_rate_padding_accepted
#verify_clean unused_second_wire_has_canonical_action

end FormalRV.Examples.CompilerExport.CanonicalInputControls
