import FormalRV.Compile.System.Physical.EncoderBackwards
import FormalRV.Compile.System.Protocol.SystemTensorEmbedding

/-! Calibration of the encoder's placed gates to the independent addressed execution adapters.
The control/target ordering is retained at arbitrary distinct physical wire addresses. -/
namespace FormalRV.Compile.EncoderPrimitiveRefinement

open Matrix FormalRV.PauliRotation FormalRV.PPM.Prog
open SignedEncoderPrimitives SignedEncoderTensor SignedPauliMatrix SystemTensorPermutation
open SystemTensorEmbedding SystemPhasePrimitive EncoderWirePlacement
open scoped Kronecker

theorem low_axis (n : Nat) (kind : PKind) :
    Matrix.reindex (pairIndex n) (pairIndex n)
      ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pkindToBQ kind).toMatrix)) =
      axisMat (n + 2) [⟨0, kind⟩] := by
  have h := tensor_pair n (fun i ↦ if i = 0 then CodeInterpretation.kindPauli kind else .I)
  have he : (fun i ↦ pauliBQ
      (if i = 0 then CodeInterpretation.kindPauli kind else .I)) = kindFn [⟨0, kind⟩] := by
    funext i
    cases kind <;> by_cases hi : i = 0 <;>
      simp [kindFn_single, hi, eq_comm, CodeInterpretation.kindPauli, pauliBQ, pkindToBQ]
  rw [he] at h
  cases kind <;> simpa [axisMat, pair, pauli, CodeInterpretation.kindPauli, pauliBQ,
    pkindToBQ, FormalRV.BQCode.Pauli.toMatrix_I_eq_one, opsMat_one] using h.symm

theorem high_axis (n : Nat) (kind : PKind) :
    Matrix.reindex (pairIndex n) (pairIndex n)
      ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ
        ((pkindToBQ kind).toMatrix ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
      axisMat (n + 2) [⟨1, kind⟩] := by
  have h := tensor_pair n (fun i ↦ if i = 1 then CodeInterpretation.kindPauli kind else .I)
  have he : (fun i ↦ pauliBQ
      (if i = 1 then CodeInterpretation.kindPauli kind else .I)) = kindFn [⟨1, kind⟩] := by
    funext i
    cases kind <;> by_cases hi : i = 1 <;>
      simp [kindFn_single, hi, eq_comm, CodeInterpretation.kindPauli, pauliBQ, pkindToBQ]
  rw [he] at h
  cases kind <;> simpa [axisMat, pair, pauli, CodeInterpretation.kindPauli, pauliBQ,
    pkindToBQ, FormalRV.BQCode.Pauli.toMatrix_I_eq_one, opsMat_one] using h.symm

theorem cnot_low (n : Nat) : placed n .cnot = applyMat (n + 2) (.CX 0 1) := by
  let X := (pkindToBQ .x).toMatrix
  let Z := (pkindToBQ .z).toMatrix
  have hc : cx = (2 : ℂ)⁻¹ •
      (1 + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Z + X ⊗ₖ 1 -
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Z) * (X ⊗ₖ 1)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    exact (SystemPrimitive.controlledCheck_projector _).symm
  rw [placed, SignedEncoderWord.matrix, hc,
    SystemPrimitive.cnot_projector (n + 2) 0 1 (by decide) (by omega) (by omega)]
  have hs (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ (A - B) = 1 ⊗ₖ A - 1 ⊗ₖ B := by
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  simp only [Matrix.kronecker_smul, hs, Matrix.kronecker_add, Matrix.one_kronecker_one]
  change Matrix.reindexAlgEquiv ℂ ℂ (pairIndex n) _ = _
  rw [map_smul, map_sub, map_add, map_add, map_one]
  have hm : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ ((1 ⊗ₖ Z) * (X ⊗ₖ 1)) =
      (1 ⊗ₖ (1 ⊗ₖ Z)) * (1 ⊗ₖ (X ⊗ₖ 1)) := by
    symm
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hm, map_mul]
  simp only [Matrix.reindexAlgEquiv_apply, X, Z, low_axis, high_axis]

theorem cnot_addressed {n : Nat} (c t : Fin (n + 2)) (h : c ≠ t) :
    SignedEncoderTableau.matrix ⟨c, t, h, .cnot⟩ = applyMat (n + 2) (.CX c.val t.val) := by
  rw [SignedEncoderTableau.matrix, cnot_low]
  have moved := controlledMatrix_reindex (permutation c t)
    (0 : Fin (n + 2)) 1 .x (by intro he; have := congrArg Fin.val he; simp at this)
  rw [controlledMatrix_x_eq_applyMat _ _ _ (by simp) (by omega) (by omega),
    controlledMatrix_x_eq_applyMat] at moved
  · simpa only [first c t h, second c t, Fin.val_zero, Fin.val_one] using moved
  · intro he
    have he' := (permutation c t).injective (Fin.ext he)
    have := congrArg Fin.val he'
    simp at this
  · exact ((permutation c t) 0).isLt
  · exact ((permutation c t) 1).isLt

#verify_clean low_axis
#verify_clean high_axis
#verify_clean cnot_low
#verify_clean cnot_addressed

end FormalRV.Compile.EncoderPrimitiveRefinement
