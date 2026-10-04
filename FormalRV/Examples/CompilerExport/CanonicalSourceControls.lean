import FormalRV.Compile.Execution.CanonicalSourceExecution

/-! A valid virtual-layout encoder must not redefine the caller's canonical source registers. -/

namespace FormalRV.Examples.CompilerExport.CanonicalSourceControls

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Compile
open TranslationValidation (GroundFactor)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def code : CodeBlock :=
  { name := "Surface1", n := 1, k := 1, d := 1, stabs := []
    logX := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .x [0])], logZ := [(FormalRV.QParamQEC.Syntax.CodeOper.uniform .z [0])] }

def place : AddressedPauliMatrix.Placement := fun address index ↦ address.2 + index
def inventory : List GroundFactor := [("LogicData", 0, 0, .z), ("LogicData", 1, 0, .z)]

def identityEncoding : ExecutionEncoding.Witness 2 2 where
  orbitCount := 1
  address := fun pair ↦ pair.2
  logicalBase := fun address ↦ address.2

def swappedEncoding : ExecutionEncoding.Witness 2 2 where
  orbitCount := 1
  address := fun pair ↦ ![0, 2, 1, 3] pair.2
  logicalBase := fun address ↦ 1 - address.2

def measurement : SourceExecution.Action := .leaf {} (.meas (.lit 0) (.lit 0))

/-- The original result is relative to an explicitly permuted logical model and remains sound. -/
theorem virtual_swap_encoding_accepted :
    ExecutionEncoding.check code place inventory {} measurement swappedEncoding = true := by
  decide +kernel

theorem canonical_identity_accepted :
    CanonicalSourceExecution.check code {} identityEncoding 2 measurement = true := by decide +kernel

/-- Adding the canonical source boundary detects that q[0] would otherwise read logical wire 1. -/
theorem canonical_swap_refused :
    CanonicalSourceExecution.check code {} swappedEncoding 2 measurement = false := by decide +kernel

theorem source_zero_is_wire_zero :
    CanonicalSourceExecution.sourceWords 2 2 {} (ExecutionMatch.ordinaryFactors (.lit 0)) =
      some [(.z, 0)] := by decide +kernel

theorem embedded_source_is_resolved :
    CanonicalSourceExecution.sourceWords 2 2 (({} : Instrument.Context).embedded (.lit 1))
      (ExecutionMatch.ordinaryFactors (.lit 0)) = some [(.z, 1)] := by decide +kernel

theorem invalid_placement_refused :
    CanonicalSourceExecution.sourceWords 2 2 { place := fun _ ↦ none }
      (ExecutionMatch.ordinaryFactors (.lit 0)) = none := by decide +kernel

theorem out_of_data_capacity_refused :
    CanonicalSourceExecution.sourceWords 1 2 {} (ExecutionMatch.ordinaryFactors (.lit 1)) =
      none := by decide +kernel

/-- High-rate block padding stays explicit instead of aliasing anc[0] with a data slot. -/
theorem padded_ancilla_offset :
    CanonicalSourceExecution.sourceWords 4 5 {}
      [{ reg := .anc, kind := .z, qubit := .lit 0 }] = some [(.z, 4)] := by decide +kernel

#verify_clean virtual_swap_encoding_accepted
#verify_clean canonical_identity_accepted
#verify_clean canonical_swap_refused
#verify_clean source_zero_is_wire_zero
#verify_clean embedded_source_is_resolved
#verify_clean invalid_placement_refused
#verify_clean out_of_data_capacity_refused
#verify_clean padded_ancilla_offset

end FormalRV.Examples.CompilerExport.CanonicalSourceControls
