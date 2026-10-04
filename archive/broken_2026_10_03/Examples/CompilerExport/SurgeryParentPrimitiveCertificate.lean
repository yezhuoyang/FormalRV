import FormalRV.Compile.SystemCheckPrimitive
import FormalRV.Compile.SystemSurgeryLift
import FormalRV.Examples.CompilerExport.SurgerySystemCertificate

/-!
All eighteen parent checks of the actual 08 compiler artifact retain their surgery carrier.
Both addresses of every one of the seventy-two CNOTs are read from the existing parsed check
atoms. The finite checks below certify the address adapter and Pauli reader, while generic
matrix theorems identify the existing Boolean gate action with the full parent instrument.

Reset/H preparation, ideal readout, fresh-check disposal and virtual routing remain explicit
contracts. CZ/CY and phase atoms from the merged checks are outside this Boolean CNOT boundary.
The actual parser, resource certificate and exact-token-spine theorem are imported unchanged.
-/

namespace FormalRV.Examples.CompilerExport.SurgeryParentPrimitiveCertificate

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.Compile
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryQuantum
open FormalRV.Compile.SystemCheckPrimitive FormalRV.Compile.SignedPauliMatrix
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev code := SurgerySystemCertificate.code
abbrev layout := SurgerySystemCertificate.layout
abbrev view := SurgerySystemCertificate.view

def gates (check : Check) : List Gate := (gateWord code.n layout true check).getD []
def word (check : Check) : List PauliString := (check.word code.n layout true).getD []

/-- Actual fresh check ancillas 7 through 24 are distinct from data and carrier ancilla 0. -/
theorem all_parent_addresses : ∀ check ∈ view.parentChecks, AddressValid layout true check := by
  decide +kernel

/-- These executable checks read both operands and the independent basis-oriented word. -/
theorem all_parent_reads : ∀ check ∈ view.parentChecks,
    gateWord code.n layout true check = some (gates check) ∧
      check.word code.n layout true = some (word check) := by decide +kernel

theorem exact_parent_gate_counts : view.parentChecks.length = 18 ∧
    (view.parentChecks.map (fun check ↦ (gates check).length)).sum = 72 ∧
      ∀ check ∈ view.parentChecks, (gates check).length = 4 := by decide +kernel

/-- Equality of complete addressed Boolean gate words, proved without evaluating matrices. -/
theorem actual_parent_gate_matrix (check : Check) (member : check ∈ view.parentChecks) :
    gateMatrix (code.n + 1) (gates check) =
      wordUnitary (code.n + 1) check.basis (word check) :=
  gateWord_matrix code.n layout true check (gates check) (word check)
    (all_parent_reads check member).1 (all_parent_reads check member).2

/-- The explicit full branch of the existing gate matrices equals the recognized check branch. -/
theorem actual_parent_gate_branch (check : Check) (member : check ∈ view.parentChecks)
    (ρ : Density (code.n + 1)) (b : Bool) :
    some (discardAncilla ((1 ⊗ₖ readout check.basis b) *
      (gateMatrix (code.n + 1) (gates check) * (ρ ⊗ₖ preparation check.basis) *
        (gateMatrix (code.n + 1) (gates check)).conjTranspose) *
      (1 ⊗ₖ readout check.basis b))) = checkBranch check code.n layout true ρ b :=
  gateWord_branch code.n layout true check (gates check) (word check)
    (all_parent_reads check member).1 (all_parent_reads check member).2 ρ b

/-- The source row selected by the actual record position is measured while the surgery
carrier is retained as an identity factor. This is a full density-matrix instrument. -/
theorem actual_parent_source_instrument (pair : Check × Nat)
    (member : pair ∈ view.parentChecks.zipIdx) :
    ∃ row, code.stabs[pair.2 % code.stabs.length]? = some row ∧
      ∀ (ρ : Density (code.n + 1)) (b : Bool),
        some (discardAncilla ((1 ⊗ₖ readout pair.1.basis b) *
          (gateMatrix (code.n + 1) (gates pair.1) * (ρ ⊗ₖ preparation pair.1.basis) *
            (gateMatrix (code.n + 1) (gates pair.1)).conjTranspose) *
          (1 ⊗ₖ readout pair.1.basis b))) =
            some (extractCheck (signedMatrix (code.n + 1)
              (SystemSurgeryLift.extend (CodeInterpretation.denseOper code.n row))) ρ b) := by
  obtain ⟨row, hrow, _, _, _, _, observable⟩ :=
    SurgerySystemCertificate.actual_source_match.2.2.2.2.2.1 pair member
  have hmember : pair.1 ∈ view.parentChecks := List.fst_mem_of_mem_zipIdx member
  refine ⟨row, hrow, fun ρ b ↦ ?_⟩
  apply (actual_parent_gate_branch pair.1 hmember ρ b).trans
  exact checkBranch_eq_extractCheck pair.1 code.n layout true _
    (SystemSurgeryLift.check_observable_lift pair.1 code.n layout _ observable) (Or.inl rfl) ρ b

private def firstParent : Check := view.parentChecks[0]'(by decide +kernel)

private def accepted (check : Check) : Bool :=
  (gateWord code.n layout true check).isSome && (check.word code.n layout true).isSome

theorem first_parent_accepted : accepted firstParent = true := by decide +kernel

theorem data_alias_refused :
    accepted { firstParent with
      ancilla := (.data, 3)
      atoms := [.controlled 0 (.data, 3) (.data, 3)] } = false := by decide +kernel

theorem carrier_alias_refused :
    accepted { firstParent with
      ancilla := (.anc, layout.surgeryAncilla)
      atoms := [.controlled 0 (.anc, layout.surgeryAncilla) (.data, 3)] } = false := by
  decide +kernel

theorem self_cnot_refused :
    accepted { firstParent with
      atoms := [.controlled 0 firstParent.ancilla firstParent.ancilla] } = false := by
  decide +kernel

theorem reversed_cnot_refused :
    accepted { firstParent with
      atoms := [.controlled 0 (.data, 3) firstParent.ancilla] } = false := by decide +kernel

theorem wrong_control_refused :
    accepted { firstParent with
      atoms := [.controlled 0 (.data, 0) (.data, 3)] } = false := by decide +kernel

theorem outside_data_refused :
    accepted { firstParent with
      atoms := [.controlled 0 firstParent.ancilla (.data, code.n)] } = false := by decide +kernel

theorem unplaced_ancilla_refused :
    accepted { firstParent with
      atoms := [.controlled 0 firstParent.ancilla (.anc, 99)] } = false := by decide +kernel

theorem cz_refused :
    accepted { firstParent with
      atoms := [.controlled 1 firstParent.ancilla (.data, 3)] } = false := by decide +kernel

theorem cy_refused :
    accepted { firstParent with
      atoms := [.controlled 2 firstParent.ancilla (.data, 3)] } = false := by decide +kernel

theorem phase_refused :
    accepted { firstParent with atoms := [.phase firstParent.ancilla] } = false := by decide +kernel

#verify_clean all_parent_addresses
#verify_clean all_parent_reads
#verify_clean exact_parent_gate_counts
#verify_clean actual_parent_gate_matrix
#verify_clean actual_parent_gate_branch
#verify_clean actual_parent_source_instrument
#verify_clean first_parent_accepted
#verify_clean data_alias_refused
#verify_clean carrier_alias_refused
#verify_clean self_cnot_refused
#verify_clean reversed_cnot_refused
#verify_clean wrong_control_refused
#verify_clean outside_data_refused
#verify_clean unplaced_ancilla_refused
#verify_clean cz_refused
#verify_clean cy_refused
#verify_clean phase_refused

end FormalRV.Examples.CompilerExport.SurgeryParentPrimitiveCertificate
