import FormalRV.Compile.Execution.CanonicalSourceExecution
import FormalRV.Compile.Injection.NamedInjectionPreparation

/-! The two quantum presentations number tensor factors in opposite orders. Reusing a
Framework wire number as a canonical source wire number is not a valid semantic bridge. -/
namespace FormalRV.CompilerArtifactTests.InjectionIndexControls

open FormalRV.Compile FormalRV.Framework

theorem canonical_zero_is_low :
    SignedPauliMatrix.signedMatrix 2 (ExactCodeEncoder.logicalWord 2 .z 0) 1 1 = -1 := by
  norm_num [SignedPauliMatrix.signedMatrix, SignedPauliMatrix.phaseScalar,
    ExactCodeEncoder.logicalWord, CodeInterpretation.kindPauli, SignedPauliMatrix.pauliAt,
    SignedPauliMatrix.pauliBQ, FormalRV.PauliRotation.opsMat, FormalRV.BQCode.Pauli.toMatrix,
    Matrix.reindex_apply, Matrix.kroneckerMap_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]

theorem framework_zero_is_high : pad_u 2 0 σz 1 1 = 1 := by
  norm_num [pad_u, Iₙ, σz, Matrix.reindex_apply, Matrix.kroneckerMap_apply, finProdFinEquiv,
    Fin.divNat, Fin.modNat, Equiv.refl_symm] <;> rfl

theorem unconverted_index_is_wrong :
    SignedPauliMatrix.signedMatrix 2 (ExactCodeEncoder.logicalWord 2 .z 0) ≠ pad_u 2 0 σz := by
  intro h
  have he := congrArg (fun M ↦ M 1 1) h
  beta_reduce at he
  rw [canonical_zero_is_low, framework_zero_is_high] at he
  norm_num at he

#verify_clean canonical_zero_is_low
#verify_clean framework_zero_is_high
#verify_clean unconverted_index_is_wrong

end FormalRV.CompilerArtifactTests.InjectionIndexControls
