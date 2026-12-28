import FormalRV.Compile.Injection.Canonical.CanonicalInjectionAxes
import FormalRV.Compile.Injection.Canonical.CanonicalInjectionReset
import FormalRV.Compile.Preparation.PreparationStates

/-! Controls for the two representation hazards in the injection bridge: ordered Pauli
phases and the old-one Kraus term of a named-state reset. -/
namespace FormalRV.CompilerArtifactTests.InjectionBridgeControls

open FormalRV.Compile FormalRV.Framework
open CanonicalPaddedOperator PreparationExecution
open scoped BigOperators

theorem zero_reset_rejects_one (ψ : Fin 2 → ℂ) :
    reset ψ 0 * proj1 * (reset ψ 0).conjTranspose = 0 := by
  ext i j
  simp [reset, proj1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem one_reset_recovers (ψ : Fin 2 → ℂ) :
    reset ψ 1 * proj1 * (reset ψ 1).conjTranspose = pureDensity ψ := by
  ext i j
  simp [reset, proj1, pureDensity, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply]

theorem full_y_mass :
    Matrix.trace (∑ old : Fin 2,
      reset (ket .yState) old * proj1 * (reset (ket .yState) old).conjTranspose) = 1 := by
  rw [Fin.sum_univ_two, zero_reset_rejects_one (ket .yState), one_reset_recovers (ket .yState),
    zero_add]
  exact PreparationStates.ket_normalized .yState

theorem dropped_y_mass :
    Matrix.trace (reset (ket .yState) 0 * proj1 *
      (reset (ket .yState) 0).conjTranspose) = 0 := by
  rw [zero_reset_rejects_one (ket .yState), Matrix.trace_zero]

theorem unreversed_product_wrong :
    CanonicalSourceExecution.product 1 [(.x, 0), (.y, 0)] ≠
      FormalRV.QParamPPM.PauliBasisConjugation.paulis 1 [⟨0, .x⟩, ⟨0, .y⟩] := by
  intro h
  have hx : SignedPauliMatrix.signedMatrix 1 (ExactCodeEncoder.logicalWord 1 .x 0) = σx := by
    simpa [CanonicalInjectionAxes.localAxis, pad_u_dim_eq_one] using!
      CanonicalInjectionAxes.logical_word 1 (0 : Fin 1) .x
  have hy : SignedPauliMatrix.signedMatrix 1 (ExactCodeEncoder.logicalWord 1 .y 0) = σy := by
    simpa [CanonicalInjectionAxes.localAxis, pad_u_dim_eq_one] using!
      CanonicalInjectionAxes.logical_word 1 (0 : Fin 1) .y
  have he := congrArg (fun M ↦ M 0 0) h
  simp only [CanonicalSourceExecution.product, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Matrix.mul_one] at he
  rw [hx, hy] at he
  norm_num [FormalRV.QParamPPM.PauliBasisConjugation.paulis,
    FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix, pad_u_dim_eq_one, σx, σy,
    Matrix.mul_apply, Fin.sum_univ_two] at he
  have hi := congrArg Complex.im he
  norm_num at hi

#verify_clean zero_reset_rejects_one
#verify_clean one_reset_recovers
#verify_clean full_y_mass
#verify_clean dropped_y_mass
#verify_clean unreversed_product_wrong

end FormalRV.CompilerArtifactTests.InjectionBridgeControls
