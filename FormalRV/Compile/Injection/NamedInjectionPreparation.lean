import FormalRV.Compile.Execution.Preparation.PreparationExecution
import FormalRV.QParamPPM.T.TPreparation

/-!
# Named T/Y service kets as prepared injection columns

This module proves that the canonical named T/Y service kets are exactly the prepared columns used
by the injection algebra: `t_column` and `y_column` identify the `column` of each ket with
`TPreparation.prepT` and `QuarterRotEncapsulation.prepY`, with normalization and phases equal rather
than equal up to phase. `t_invariant` and `y_invariant` state the Pauli invariants of the two
columns.
-/

namespace FormalRV.Compile.NamedInjectionPreparation

open FormalRV.Core FormalRV.PPM FormalRV.QParamPPM
open Matrix Complex

noncomputable def column (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ if j = 0 then ψ i else 0

private theorem sqrt_coefficient : (Real.sqrt 2 : ℂ) / 2 = 1 / (Real.sqrt 2 : ℂ) := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  apply (div_eq_div_iff (by norm_num) hn).mpr
  simpa only [← pow_two, one_mul] using hs

theorem t_column : column (PreparationExecution.ket .tState) = TPreparation.prepT := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [column, PreparationExecution.ket, MagicStateTeleport.tKet, TPreparation.prepT,
      tMatrix, hMatrix, proj0, Matrix.mul_apply, Fin.sum_univ_two, EightTToCCZ.ω,
      div_eq_mul_inv]
  all_goals simpa only [div_eq_mul_inv, one_mul] using sqrt_coefficient.symm

theorem y_column : column (PreparationExecution.ket .yState) =
    QuarterRotEncapsulation.prepY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [column, PreparationExecution.ket, QuarterRotChannel.yKet,
      QuarterRotEncapsulation.prepY, sMatrix, hMatrix, proj0, Matrix.mul_apply,
      Fin.sum_univ_two, div_eq_mul_inv]
  all_goals simpa only [div_eq_mul_inv, one_mul] using sqrt_coefficient.symm

theorem t_invariant :
    σx * column (PreparationExecution.ket .tState) =
      ((Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2) •
        column (PreparationExecution.ket .tState) +
      (2 * (Real.cos (Real.pi / 8) : ℂ) * (Real.sin (Real.pi / 8) : ℂ) * I) •
        (σz * column (PreparationExecution.ket .tState)) := by
  rw [t_column]
  exact TPreparation.prepT_invariant

theorem y_invariant : σx * column (PreparationExecution.ket .yState) =
    I • (σz * column (PreparationExecution.ket .yState)) := by
  rw [y_column]
  exact QuarterRotEncapsulation.σx_mul_prepY

#verify_clean t_column
#verify_clean y_column
#verify_clean t_invariant
#verify_clean y_invariant

end FormalRV.Compile.NamedInjectionPreparation
