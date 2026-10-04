import FormalRV.Compile.System.Physical.EncoderSingleRefinement

/-! Every local matrix, including a nonunitary Kraus term, follows the same physical wire
permutation as the existing Pauli operators. Exact complex entries and phases are retained. -/
namespace FormalRV.Compile.SystemSinglePermutation

open Matrix FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open SystemTensorPermutation SystemTensorEmbedding

noncomputable def ci (M : Matrix (Fin 2) (Fin 2) ℂ) := (M 0 0 + M 1 1) / 2
noncomputable def cx (M : Matrix (Fin 2) (Fin 2) ℂ) := (M 0 1 + M 1 0) / 2
noncomputable def cy (M : Matrix (Fin 2) (Fin 2) ℂ) := Complex.I * (M 0 1 - M 1 0) / 2
noncomputable def cz (M : Matrix (Fin 2) (Fin 2) ℂ) := (M 0 0 - M 1 1) / 2

theorem expansion (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ci M • 1 + cx M • (pkindToBQ .x).toMatrix +
      cy M • (pkindToBQ .y).toMatrix + cz M • (pkindToBQ .z).toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ci, cx, cy, cz, pkindToBQ, FormalRV.BQCode.Pauli.toMatrix,
      Matrix.smul_apply, Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem padded_expansion (width : Nat) (q : Fin width) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u width (width - q.val - 1) M = ci M • 1 +
      cx M • axisMat width [⟨q.val, .x⟩] + cy M • axisMat width [⟨q.val, .y⟩] +
      cz M • axisMat width [⟨q.val, .z⟩] := by
  have hi : pad_u width (width - q.val - 1) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← σi_eq_one]
    exact pad_u_id (by have := q.isLt; omega)
  conv_lhs => rw [expansion M]
  simp only [pad_u_add, pad_u_smul, hi]
  rw [CanonicalInjectionAxes.axis width q .x, CanonicalInjectionAxes.axis width q .y,
    CanonicalInjectionAxes.axis width q .z]
  rfl

theorem reindex {width : Nat} (σ : Equiv.Perm (Fin width)) (q : Fin width)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (pad_u width (width - q.val - 1) M) =
      pad_u width (width - (σ q).val - 1) M := by
  rw [padded_expansion, padded_expansion]
  change Matrix.reindexAlgEquiv ℂ ℂ (basisPerm σ) _ = _
  simp only [map_add, map_smul, map_one, Matrix.reindexAlgEquiv_apply, axisMat_reindex]

#verify_clean expansion
#verify_clean padded_expansion
#verify_clean reindex

end FormalRV.Compile.SystemSinglePermutation
