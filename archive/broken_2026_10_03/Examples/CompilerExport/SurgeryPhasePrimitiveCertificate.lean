import FormalRV.Compile.SystemCheckPhase
import FormalRV.Examples.CompilerExport.SurgeryParentPrimitiveCertificate

/-!
Every retained atom in all twenty-four checks of the actual 08 surgery artifact is read into
the existing normalized rotation dictionary. The source-bound merged/bare and parent check
instruments follow through the unchanged `Check.word`, `wordUnitary` and `checkBranch`.
The parent specialization is also identified with its independent Boolean CNOT matrix proof.

This closes the actual address/word bridge under the explicitly declared virtual primitive
refinement, reset/H, readout, routing and decoder contracts. It does not introduce another
channel interpreter, assume a physical pulse implementation, or add rotation resource charges.
-/

namespace FormalRV.Examples.CompilerExport.SurgeryPhasePrimitiveCertificate

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.Compile
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryQuantum
open FormalRV.Compile.SystemCheckPhase FormalRV.Compile.SignedPauliMatrix
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev code := SurgerySystemCertificate.code
abbrev layout := SurgerySystemCertificate.layout
abbrev view := SurgerySystemCertificate.view
abbrev logical := SurgerySystemCertificate.logical

def checks : List Check := view.mergeChecks ++ view.parentChecks
def atoms (check : Check) : List Resolved := (resolveWord code.n layout true check).getD []
def word (check : Check) : List PauliString := (check.word code.n layout true).getD []

theorem all_addresses_valid : ∀ check ∈ checks,
    SystemCheckPrimitive.AddressValid layout true check := by decide +kernel

theorem all_actual_reads : ∀ check ∈ checks,
    resolveWord code.n layout true check = some (atoms check) ∧
      check.word code.n layout true = some (word check) := by decide +kernel

/-- Count only actual retained primitives, never the mathematical dictionary's rotations. -/
theorem actual_primitive_counts : checks.length = 24 ∧
    ((checks.map atoms).flatten.countP
      (fun atom ↦ match atom with | .controlled _ _ .x => true | _ => false)) = 78 ∧
    ((checks.map atoms).flatten.countP
      (fun atom ↦ match atom with | .controlled _ _ .y => true | _ => false)) = 9 ∧
    ((checks.map atoms).flatten.countP
      (fun atom ↦ match atom with | .controlled _ _ .z => true | _ => false)) = 0 ∧
    ((checks.map atoms).flatten.countP
      (fun atom ↦ match atom with | .phase _ => true | _ => false)) = 3 := by decide +kernel

theorem actual_word_matrix (check : Check) (member : check ∈ checks) :
    wordMatrix (code.n + 1) (atoms check) =
      wordUnitary (code.n + 1) check.basis (word check) :=
  word_matrix code.n layout true check (atoms check) (word check)
    (all_actual_reads check member).1 (all_actual_reads check member).2

theorem actual_word_branch (check : Check) (member : check ∈ checks)
    (ρ : Density (code.n + 1)) (b : Bool) :
    some (discardAncilla ((1 ⊗ₖ readout check.basis b) *
      (wordMatrix (code.n + 1) (atoms check) * (ρ ⊗ₖ preparation check.basis) *
        (wordMatrix (code.n + 1) (atoms check)).conjTranspose) *
      (1 ⊗ₖ readout check.basis b))) = checkBranch check code.n layout true ρ b :=
  word_branch code.n layout true check (atoms check) (word check)
    (all_actual_reads check member).1 (all_actual_reads check member).2 ρ b

/-- The mixed primitive refinement and independently addressed Boolean CNOT path agree. -/
theorem parent_agrees_boolean (check : Check) (member : check ∈ view.parentChecks) :
    wordMatrix (code.n + 1) (atoms check) = SystemCheckPrimitive.gateMatrix (code.n + 1)
      (SurgeryParentPrimitiveCertificate.gates check) :=
  (actual_word_matrix check (List.mem_append_right _ member)).trans
    (SurgeryParentPrimitiveCertificate.actual_parent_gate_matrix check member).symm

/-- Source matching fixes the signed observable of each actual connection/bare record. -/
theorem actual_merge_source_instrument (pair : Check × Nat)
    (member : pair ∈ view.mergeChecks.zipIdx) (ρ : Density (code.n + 1)) (b : Bool) :
    some (discardAncilla ((1 ⊗ₖ readout pair.1.basis b) *
      (wordMatrix (code.n + 1) (atoms pair.1) * (ρ ⊗ₖ preparation pair.1.basis) *
        (wordMatrix (code.n + 1) (atoms pair.1)).conjTranspose) *
      (1 ⊗ₖ readout pair.1.basis b))) =
        some (extractCheck (signedMatrix (code.n + 1)
          (if pair.2 % 2 = 0 then connection logical else bare code.n)) ρ b) :=
  (actual_word_branch pair.1
    (List.mem_append_left _ (List.fst_mem_of_mem_zipIdx member)) ρ b).trans
      (SurgerySystemCertificate.merge_check_instrument pair member ρ b)

/-- Reuse the already certified source row and Boolean parent instrument, retaining carrier I. -/
theorem actual_parent_source_instrument (pair : Check × Nat)
    (member : pair ∈ view.parentChecks.zipIdx) :
    ∃ row, code.stabs[pair.2 % code.stabs.length]? = some row ∧
      ∀ (ρ : Density (code.n + 1)) (b : Bool),
        some (discardAncilla ((1 ⊗ₖ readout pair.1.basis b) *
          (wordMatrix (code.n + 1) (atoms pair.1) * (ρ ⊗ₖ preparation pair.1.basis) *
            (wordMatrix (code.n + 1) (atoms pair.1)).conjTranspose) *
          (1 ⊗ₖ readout pair.1.basis b))) =
            some (extractCheck (signedMatrix (code.n + 1)
              (SystemSurgeryLift.extend (CodeInterpretation.denseOper code.n row))) ρ b) := by
  obtain ⟨row, hrow, hbranch⟩ :=
    SurgeryParentPrimitiveCertificate.actual_parent_source_instrument pair member
  refine ⟨row, hrow, fun ρ b ↦ ?_⟩
  rw [parent_agrees_boolean pair.1 (List.fst_mem_of_mem_zipIdx member)]
  exact hbranch ρ b

private def firstConnection : Check := view.mergeChecks[0]'(by decide +kernel)

private def matchesConnection (check : Check) : Bool :=
  (resolveWord code.n layout true check).isSome &&
    decide (check.observable code.n layout true = some (connection logical))

private def noSign : Check := { firstConnection with
  atoms := firstConnection.atoms.filter (fun atom ↦
    match atom with | .phase _ => false | _ => true) }

/-- Reversing the S/S† orientation of one CY implements controlled -Y: one extra check-Z. -/
private def negativeCY : Check := { firstConnection with
  atoms := firstConnection.atoms.flatMap (fun atom ↦ match atom with
    | .controlled 2 control (.data, 0) => [.phase control, atom]
    | _ => [atom]) }

theorem first_connection_accepted : matchesConnection firstConnection = true := by decide +kernel

/-- Valid primitive syntax alone does not verify the source sign. -/
theorem missing_sign_resolves : (resolveWord code.n layout true noSign).isSome = true := by
  decide +kernel

theorem missing_sign_refused : matchesConnection noSign = false := by decide +kernel

theorem negative_cy_resolves : (resolveWord code.n layout true negativeCY).isSome = true := by
  decide +kernel

theorem negative_cy_wrong_observable : negativeCY.observable code.n layout true =
    some (connection ⟨.plus, logical.ops⟩) := by decide +kernel

theorem negative_cy_refused : matchesConnection negativeCY = false := by decide +kernel

theorem doubled_sign_refused : matchesConnection { firstConnection with
    atoms := firstConnection.atoms ++ [.phase firstConnection.ancilla] } = false := by
  decide +kernel

theorem misplaced_sign_refused : matchesConnection { firstConnection with
    atoms := firstConnection.atoms.map (fun atom ↦ match atom with
      | .phase _ => .phase (.data, 0) | _ => atom) } = false := by decide +kernel

theorem cy_changed_to_cz_refused : matchesConnection { firstConnection with
    atoms := firstConnection.atoms.map (fun atom ↦ match atom with
      | .controlled 2 c t => .controlled 1 c t | _ => atom) } = false := by decide +kernel

theorem reversed_operand_refused : matchesConnection { firstConnection with
    atoms := firstConnection.atoms.map (fun atom ↦ match atom with
      | .controlled gate c t => .controlled gate t c | _ => atom) } = false := by decide +kernel

theorem data_alias_refused : matchesConnection { firstConnection with
    ancilla := (.data, 0)
    atoms := [.controlled 2 (.data, 0) (.data, 0)] } = false := by decide +kernel

theorem carrier_alias_refused : matchesConnection { firstConnection with
    ancilla := (.anc, layout.surgeryAncilla)
    atoms := [.controlled 2 (.anc, layout.surgeryAncilla) (.data, 0)] } = false := by decide +kernel

theorem outside_data_refused : matchesConnection { firstConnection with
    atoms := [.controlled 2 firstConnection.ancilla (.data, code.n)] } = false := by decide +kernel

theorem unsupported_primitive_refused : matchesConnection { firstConnection with
    atoms := [.controlled 42 firstConnection.ancilla (.data, 0)] } = false := by decide +kernel

#verify_clean all_addresses_valid
#verify_clean all_actual_reads
#verify_clean actual_primitive_counts
#verify_clean actual_word_matrix
#verify_clean actual_word_branch
#verify_clean parent_agrees_boolean
#verify_clean actual_merge_source_instrument
#verify_clean actual_parent_source_instrument
#verify_clean first_connection_accepted
#verify_clean missing_sign_resolves
#verify_clean missing_sign_refused
#verify_clean negative_cy_resolves
#verify_clean negative_cy_wrong_observable
#verify_clean negative_cy_refused
#verify_clean doubled_sign_refused
#verify_clean misplaced_sign_refused
#verify_clean cy_changed_to_cz_refused
#verify_clean reversed_operand_refused
#verify_clean data_alias_refused
#verify_clean carrier_alias_refused
#verify_clean outside_data_refused
#verify_clean unsupported_primitive_refused

end FormalRV.Examples.CompilerExport.SurgeryPhasePrimitiveCertificate
