import FormalRV.Compile.Execution.Preparation.PreparationObservation
import FormalRV.Compile.Preparation.PreparationStates
import FormalRV.Compile.Preparation.PreparationPositivity

/-!
# Reading and discarding a reset helper

Reading and discarding a reset helper leaves a scalar-weighted spectator state; the spectator input may be
entangled with the old helper before reset. This module proves the general laws `tensor_trace`,
`readout_reset`, `projector_tensor` and `projector_reindex`, and for the Y state `yDensity` the readout
weights and resets `y_readout_weight`, `y_readout_reset` and `y_tensor_readout`.
-/

namespace FormalRV.Compile.PreparedHelperTrace

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open PreparationExecution PreparationObservation
open scoped BigOperators Kronecker

variable {s p : Type*} [Fintype s] [Fintype p] [DecidableEq s] [DecidableEq p]

omit [Fintype s] [DecidableEq s] [DecidableEq p] in
theorem tensor_trace (A : Matrix s s ℂ) (B : Matrix p p ℂ) :
    partialTrace (A ⊗ₖ B) = Matrix.trace B • A := by
  ext i j
  simp only [partialTrace, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag,
    Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_comm _ _

theorem readout_reset (ψ : p → ℂ) (M : Matrix p p ℂ)
    (ρ : Matrix (s × p) (s × p) ℂ) :
    partialTrace (encodePort M (deliver ψ ρ)) =
      Matrix.trace (M * pureDensity ψ * M.conjTranspose) • partialTrace ρ := by
  rw [deliver_eq_replace]
  simp only [replace, encodePort, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  exact tensor_trace _ _

theorem projector_tensor (M : Matrix p p ℂ) (b : Bool) :
    projHalf ((1 : Matrix s s ℂ) ⊗ₖ M) b =
      (1 : Matrix s s ℂ) ⊗ₖ projHalf M b := by
  simp only [projHalf, Matrix.kronecker_smul, Matrix.kronecker_add,
    Matrix.one_kronecker_one]

theorem projector_reindex {t : Type*} [Fintype t] [DecidableEq t]
    (M : Matrix s s ℂ) (e : t ≃ s) (b : Bool) :
    (projHalf M b).submatrix e e = projHalf (M.submatrix e e) b := by
  ext i j
  change (2⁻¹ : ℂ) * ((1 : Matrix s s ℂ) (e i) (e j) +
    (if b then (-1 : ℂ) else 1) * M (e i) (e j)) =
    (2⁻¹ : ℂ) * ((1 : Matrix t t ℂ) i j +
      (if b then (-1 : ℂ) else 1) * M (e i) (e j))
  simp only [Matrix.one_apply, e.injective.eq_iff]

omit [Fintype s] [Fintype p] [DecidableEq p] in
theorem tensor_adjoint (M : Matrix p p ℂ) :
    ((1 : Matrix s s ℂ) ⊗ₖ M).conjTranspose =
      (1 : Matrix s s ℂ) ⊗ₖ M.conjTranspose := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

noncomputable def yDensity : Matrix (Fin 2) (Fin 2) ℂ := pureDensity (ket .yState)

theorem y_x_trace : Matrix.trace (σx * yDensity) = 0 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, σx,
    yDensity, pureDensity, ket, QuarterRotChannel.yKet]
  ring

theorem y_readout_weight (outcome : Bool) :
    Matrix.trace (projHalf σx outcome * yDensity *
      (projHalf σx outcome).conjTranspose) = (1 / 2 : ℂ) := by
  have hx : σx * σx = 1 := by simpa only [σi_eq_one] using! σx_mul_σx
  have hh : σx.conjTranspose = σx := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  have hn : Matrix.trace yDensity = 1 :=
    PreparationStates.ket_normalized .yState
  rw [FormalRV.PauliRotation.projHalf_hermitian σx hh,
    Matrix.trace_mul_comm (projHalf σx outcome * yDensity),
    ← Matrix.mul_assoc, FormalRV.QEC.Semantics.Instr.projHalf_idem hx outcome]
  cases outcome <;>
    simp [projHalf, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, hn, y_x_trace]

theorem y_readout_reset (outcome : Bool) (ρ : Matrix (s × Fin 2) (s × Fin 2) ℂ) :
    partialTrace (encodePort (projHalf σx outcome) (deliver (ket .yState) ρ)) =
      (1 / 2 : ℂ) • partialTrace ρ := by
  refine (readout_reset _ _ _).trans ?_
  change Matrix.trace (projHalf σx outcome * yDensity *
    (projHalf σx outcome).conjTranspose) • partialTrace ρ = _
  rw [y_readout_weight]

theorem y_tensor_readout (outcome : Bool) (ρ : Matrix (s × Fin 2) (s × Fin 2) ℂ) :
    partialTrace (((1 : Matrix s s ℂ) ⊗ₖ projHalf σx outcome) *
      deliver (p := Fin 2) (ket .yState) ρ *
      ((1 : Matrix s s ℂ) ⊗ₖ projHalf σx outcome).conjTranspose) =
      (1 / 2 : ℂ) • partialTrace ρ := by
  rw [tensor_adjoint]
  exact y_readout_reset outcome ρ

#verify_clean tensor_trace
#verify_clean readout_reset
#verify_clean projector_tensor
#verify_clean projector_reindex
#verify_clean tensor_adjoint
#verify_clean y_x_trace
#verify_clean y_readout_weight
#verify_clean y_readout_reset
#verify_clean y_tensor_readout

end FormalRV.Compile.PreparedHelperTrace
