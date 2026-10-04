import FormalRV.Compile.System.Physical.EncoderPrimitiveRefinement
import FormalRV.Compile.Injection.CanonicalInjectionAxes

/-! Every encoder single-qubit primitive agrees with the existing padded circuit operator.
The older circuit API counts wires from the high end, so source wire q maps to width-q-1.
No global phase is discarded in the H, S, S-dagger or X adapters. -/
namespace FormalRV.Compile.EncoderSingleRefinement

open Matrix FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open SignedEncoderPrimitives SignedEncoderTensor EncoderPrimitiveRefinement
open SystemTensorPermutation SystemTensorEmbedding EncoderWirePlacement
open scoped Kronecker

noncomputable def identityCoefficient : Single → ℂ
  | .s => (1 + Complex.I) / 2
  | .sdg => (1 - Complex.I) / 2
  | _ => 0

noncomputable def xCoefficient : Single → ℂ
  | .h => (Real.sqrt 2 / 2 : ℝ)
  | .x => 1
  | _ => 0

noncomputable def zCoefficient : Single → ℂ
  | .h => (Real.sqrt 2 / 2 : ℝ)
  | .s => (1 - Complex.I) / 2
  | .sdg => (1 + Complex.I) / 2
  | .x => 0

theorem local_expansion (g : Single) : gate g = identityCoefficient g • 1 +
    xCoefficient g • (pkindToBQ .x).toMatrix + zCoefficient g • (pkindToBQ .z).toMatrix := by
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [gate, identityCoefficient, xCoefficient, zCoefficient, pkindToBQ,
      FormalRV.BQCode.Pauli.toMatrix, hMatrix, sMatrix, sdagMatrix, σx,
      Matrix.smul_apply, Matrix.one_apply, Complex.ofReal_div] <;> ring

theorem low_expansion (n : Nat) (g : Single) : placed n (.control g) =
    identityCoefficient g • 1 + xCoefficient g • axisMat (n + 2) [⟨0, .x⟩] +
      zCoefficient g • axisMat (n + 2) [⟨0, .z⟩] := by
  rw [placed, SignedEncoderWord.matrix, local_expansion]
  simp only [Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  change Matrix.reindexAlgEquiv ℂ ℂ (pairIndex n) _ = _
  simp only [map_add, map_smul, map_one, Matrix.reindexAlgEquiv_apply, low_axis]

theorem high_expansion (n : Nat) (g : Single) : placed n (.target g) =
    identityCoefficient g • 1 + xCoefficient g • axisMat (n + 2) [⟨1, .x⟩] +
      zCoefficient g • axisMat (n + 2) [⟨1, .z⟩] := by
  rw [placed, SignedEncoderWord.matrix, local_expansion]
  simp only [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.kronecker_add,
    Matrix.kronecker_smul, Matrix.one_kronecker_one]
  change Matrix.reindexAlgEquiv ℂ ℂ (pairIndex n) _ = _
  simp only [map_add, map_smul, map_one, Matrix.reindexAlgEquiv_apply, high_axis]

theorem padded_expansion (width : Nat) (q : Fin width) (g : Single) :
    pad_u width (width - q.val - 1) (gate g) = identityCoefficient g • 1 +
      xCoefficient g • axisMat width [⟨q.val, .x⟩] +
      zCoefficient g • axisMat width [⟨q.val, .z⟩] := by
  have hi : pad_u width (width - q.val - 1) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← σi_eq_one]
    exact pad_u_id (by have := q.isLt; omega)
  rw [local_expansion]
  simp only [pad_u_add, pad_u_smul, hi]
  rw [CanonicalInjectionAxes.axis width q .x, CanonicalInjectionAxes.axis width q .z]
  rfl

theorem control_addressed {n : Nat} (c t : Fin (n + 2)) (h : c ≠ t) (g : Single) :
    SignedEncoderTableau.matrix ⟨c, t, h, .control g⟩ =
      pad_u (n + 2) (n + 2 - c.val - 1) (gate g) := by
  rw [SignedEncoderTableau.matrix, low_expansion, padded_expansion]
  change Matrix.reindexAlgEquiv ℂ ℂ (basisPerm (permutation c t)) _ = _
  simp only [map_add, map_smul, map_one, Matrix.reindexAlgEquiv_apply]
  have hx := axisMat_reindex (permutation c t) (0 : Fin (n + 2)) .x
  have hz := axisMat_reindex (permutation c t) (0 : Fin (n + 2)) .z
  simp only [Fin.val_zero, first c t h] at hx hz
  rw [hx, hz]

theorem target_addressed {n : Nat} (c t : Fin (n + 2)) (h : c ≠ t) (g : Single) :
    SignedEncoderTableau.matrix ⟨c, t, h, .target g⟩ =
      pad_u (n + 2) (n + 2 - t.val - 1) (gate g) := by
  rw [SignedEncoderTableau.matrix, high_expansion, padded_expansion]
  change Matrix.reindexAlgEquiv ℂ ℂ (basisPerm (permutation c t)) _ = _
  simp only [map_add, map_smul, map_one, Matrix.reindexAlgEquiv_apply]
  have hx := axisMat_reindex (permutation c t) (1 : Fin (n + 2)) .x
  have hz := axisMat_reindex (permutation c t) (1 : Fin (n + 2)) .z
  simp only [Fin.val_one, second c t] at hx hz
  rw [hx, hz]

#verify_clean local_expansion
#verify_clean low_expansion
#verify_clean high_expansion
#verify_clean padded_expansion
#verify_clean control_addressed
#verify_clean target_addressed

end FormalRV.Compile.EncoderSingleRefinement
