import FormalRV.Compile.Preparation.CanonicalPreparation

/-! Source reset coordinates remain canonical across data padding and multi-qubit resource ports. -/

namespace FormalRV.Examples.CompilerExport.CanonicalPreparationControls

open FormalRV.QParamPPM
open FormalRV.Compile
open CanonicalPreparation

def exactReset (width start : Nat) (h : start + 1 ≤ width) (ψ : Fin 2 → GaussianInt)
    (old : Fin 2) : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) GaussianInt :=
  fun i j ↦
    if (partition width start 1 h i).1 = (partition width start 1 h j).1 ∧
        (partition width start 1 h j).2 = old then
      ψ (partition width start 1 h i).2
    else 0

theorem exactReset_correct (width start : Nat) (h : start + 1 ≤ width)
    (ψ : Fin 2 → GaussianInt) (old : Fin 2) :
    (exactReset width start h ψ old).map GaussianInt.toComplex =
      (PreparationExecution.resetKraus (fun i ↦ GaussianInt.toComplex (ψ i)) old).submatrix
        (partition width start 1 h) (partition width start 1 h) := by
  funext i j
  simp only [exactReset, Matrix.map_apply, Matrix.submatrix_apply, PreparationExecution.resetKraus]
  split <;> simp

theorem zero_reset_wire_zero (old : Fin 2) :
    ExactCodeEncoder.exactSigned 2 (ExactCodeEncoder.logicalWord 2 .z 0) *
      exactReset 2 0 (by decide) ![1, 0] old = exactReset 2 0 (by decide) ![1, 0] old := by
  fin_cases old <;> decide +kernel

theorem plus_reset_wire_one (old : Fin 2) :
    ExactCodeEncoder.exactSigned 3 (ExactCodeEncoder.logicalWord 3 .x 1) *
      exactReset 3 1 (by decide) ![1, 1] old = exactReset 3 1 (by decide) ![1, 1] old := by
  fin_cases old <;> decide +kernel

theorem wrong_zero_reset_wire_refused :
    ExactCodeEncoder.exactSigned 2 (ExactCodeEncoder.logicalWord 2 .z 1) *
      exactReset 2 0 (by decide) ![1, 0] 0 ≠ exactReset 2 0 (by decide) ![1, 0] 0 := by
  decide +kernel

theorem complex_zero_reset_action (old : Fin 2) :
    SignedPauliMatrix.signedMatrix 2 (ExactCodeEncoder.logicalWord 2 .z 0) *
      (PreparationExecution.resetKraus (fun i ↦ GaussianInt.toComplex (![1, 0] i)) old).submatrix
        (partition 2 0 1 (by decide)) (partition 2 0 1 (by decide)) =
      (PreparationExecution.resetKraus (fun i ↦ GaussianInt.toComplex (![1, 0] i)) old).submatrix
        (partition 2 0 1 (by decide)) (partition 2 0 1 (by decide)) := by
  have h := congrArg (Matrix.map · GaussianInt.toComplex) (zero_reset_wire_zero old)
  simpa only [Matrix.map_mul, ExactCodeEncoder.exactSigned_correct, exactReset_correct] using h

theorem middle_single_qubit : partition 4 1 1 (by decide) (6 : Fin 16) = (2, 1) := by
  decide +kernel

theorem first_wire_is_least_significant :
    partition 2 0 1 (by decide) (2 : Fin 4) = (1, 0) := by decide +kernel

theorem ccz_middle_three_qubits :
    partition 5 1 3 (by decide) (21 : Fin 32) = (3, 2) := by decide +kernel

theorem ccz_all_ones : partition 5 1 3 (by decide) (31 : Fin 32) = (3, 7) := by decide +kernel

theorem padded_ancilla_available : (carrier 2 3 .tState 0).isSome = true := by decide +kernel

theorem adjacent_ancilla_outside_register : (carrier 2 3 .tState 1).isSome = false := by decide +kernel

theorem ccz_requires_three_logical_wires :
    (carrier 1 3 .cczState 0).isSome = false ∧ (carrier 1 4 .cczState 0).isSome = true := by
  decide +kernel

theorem unresolved_data_placement_refused :
    checkLeaf 2 3 { place := fun _ ↦ none } (.meas (.lit 0) (.lit 0)) = false := by decide +kernel

theorem data_access_cannot_cross_ancilla_offset :
    checkLeaf 2 3 {} (.meas (.lit 2) (.lit 0)) = false := by decide +kernel

theorem ancilla_factor_uses_padded_offset :
    CanonicalSourceExecution.sourceWords 2 3 {} [⟨.lit 0, .z, .anc⟩] = some [(.z, 2)] := by
  decide +kernel

theorem checked_replacement_sequence :
    check 0 1 (.seq (.leaf {} (.prepMagic .tState (.lit 0)))
      (.seq (.leaf {} (.prepMagic .yState (.lit 0)))
        (.leaf {} (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩)))) = true := by decide +kernel

#verify_clean middle_single_qubit
#verify_clean exactReset_correct
#verify_clean zero_reset_wire_zero
#verify_clean plus_reset_wire_one
#verify_clean wrong_zero_reset_wire_refused
#verify_clean complex_zero_reset_action
#verify_clean first_wire_is_least_significant
#verify_clean ccz_middle_three_qubits
#verify_clean ccz_all_ones
#verify_clean padded_ancilla_available
#verify_clean adjacent_ancilla_outside_register
#verify_clean ccz_requires_three_logical_wires
#verify_clean unresolved_data_placement_refused
#verify_clean data_access_cannot_cross_ancilla_offset
#verify_clean ancilla_factor_uses_padded_offset
#verify_clean checked_replacement_sequence

end FormalRV.Examples.CompilerExport.CanonicalPreparationControls
