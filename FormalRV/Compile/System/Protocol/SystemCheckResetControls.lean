import FormalRV.Compile.System.Protocol.SystemCheckReset

/-! Small entangled-input and missing-preparation controls for the existing reset channel. -/

namespace FormalRV.Compile.SystemCheckResetControls

open Matrix FormalRV.PauliRotation
open PreparationExecution SystemCheckReset SystemControlled
open FormalRV.QEC.Semantics.CanonicalSurgery FormalRV.QEC.Semantics.Instr
open scoped Kronecker

private theorem z_hermitian : Z1ᴴ = Z1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Z1]

noncomputable def bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j ↦ if i.1 = i.2 ∧ j.1 = j.2 then (2 : ℂ)⁻¹ else 0

theorem bell_marginal : discardAncilla bell = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [discardAncilla, bell, Fin.sum_univ_succ]

/-- A previously entangled check is replaced, without postselecting the data. -/
theorem reset_entangled_input :
    deliver zero bell = ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
      projHalf Z1 false := by
  rw [deliver_eq_replace, replace, partialTrace_eq_discard, bell_marginal, zero_density]

theorem reset_is_not_identity : deliver zero bell ≠ bell := by
  intro same
  have entry := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦ M (1, 1) (1, 1)) same
  rw [reset_entangled_input] at entry
  norm_num [bell, Matrix.kroneckerMap_apply, projHalf_Z1_false] at entry

/-- Omitting the required H/plus preparation changes even the probability of an X-read branch. -/
theorem zero_prepared_x_branch :
    discardAncilla ((1 ⊗ₖ projHalf X1 false) *
      (controlledCheck Z1 * (projHalf Z1 false ⊗ₖ projHalf Z1 false) *
        (controlledCheck Z1)ᴴ) * (1 ⊗ₖ projHalf X1 false)) =
      (2⁻¹ : ℂ) • projHalf Z1 false := by
  rw [zeroPreparedCheck_does_nothing Z1 _ z_hermitian]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, discardAncilla_tensor]
  congr 1
  norm_num [projHalf, X1, Z1, sgn, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.trace_fin_two]

theorem missing_preparation_changes_branch :
    (2⁻¹ : ℂ) • projHalf Z1 false ≠
      extractCheck Z1 (projHalf Z1 false) false := by
  rw [extractCheck_eq Z1 _ z_hermitian, projHalf_idem Z1_inv, projHalf_idem Z1_inv]
  intro same
  have entry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) same
  norm_num [projHalf_Z1_false] at entry

#verify_clean bell_marginal
#verify_clean reset_entangled_input
#verify_clean reset_is_not_identity
#verify_clean zero_prepared_x_branch
#verify_clean missing_preparation_changes_branch

end FormalRV.Compile.SystemCheckResetControls
