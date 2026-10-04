import FormalRV.Compile.System.Physical.SignedEncoderWord

/-! A nonzero, normalized two-qubit preparation and a wrong-phase control. This checks the
quantum composition rules; machine resource admission is tested separately by the VM suite. -/
namespace FormalRV.Examples.EncoderPhase

open Matrix FormalRV.Compile SignedEncoderWord SignedEncoderPrimitives SignedPauliMatrix
open scoped Kronecker

def zero (i : Fin 2 × Fin 2) : ℂ := if i = (0, 0) then 1 else 0

def gates : List Step := [.control .h, .control .s, .cnot]

noncomputable def U := SystemControlled.chronologicalProduct (gates.map matrix)
noncomputable def prepared := U *ᵥ zero

theorem zero_rows :
    observable (.plus, .Z, .I) *ᵥ zero = zero ∧
      observable (.plus, .I, .Z) *ᵥ zero = zero := by
  constructor <;> ext ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
    norm_num [observable, pair, pauli, pauliBQ, FormalRV.BQCode.Pauli.toMatrix,
      phaseScalar, zero, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply]

/-- Both independent output stabilizers hold for the actual chronological matrix product. -/
theorem prepared_rows :
    observable (.plus, .Y, .X) *ᵥ prepared = prepared ∧
      observable (.plus, .Z, .Z) *ᵥ prepared = prepared := by
  constructor
  · simpa only [gates, phase_bell_rows.1] using
      word_eigenstate gates (.plus, .Z, .I) zero zero_rows.1
  · simpa only [gates, phase_bell_rows.2] using
      word_eigenstate gates (.plus, .I, .Z) zero zero_rows.2

theorem prepared_normalized : star prepared ⬝ᵥ prepared = 1 := by
  have hu : Uᴴ * U = 1 := word_isometry gates
  rw [prepared, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hu, Matrix.vecMul_one]
  norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, zero]

theorem prepared_nonzero : prepared ≠ 0 := by
  intro h
  have hn := prepared_normalized
  simp [h] at hn

/-- Replacing S by S-dagger flips an observable of the prepared state. -/
theorem reversed_phase_row :
    let v := SystemControlled.chronologicalProduct
      ([.control .h, .control .sdg, .cnot].map matrix) *ᵥ zero
    observable (.minus, .Y, .X) *ᵥ v = v := by
  simpa only [reversed_phase_changes_state] using
    word_eigenstate [.control .h, .control .sdg, .cnot] (.plus, .Z, .I) zero zero_rows.1

#verify_clean zero_rows
#verify_clean prepared_rows
#verify_clean prepared_normalized
#verify_clean prepared_nonzero
#verify_clean reversed_phase_row

end FormalRV.Examples.EncoderPhase
