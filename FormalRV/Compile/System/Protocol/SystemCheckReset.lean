import FormalRV.Compile.Execution.PreparationExecution
import FormalRV.Compile.System.Protocol.SystemCheckSpectators

/-!
Reuse the existing Kraus-sum replacement channel for a check ancilla at a supplied physical
coordinate. Reset is applied to an arbitrary incoming ambient matrix, including an ancilla
entangled with the retained registers. The optional existing H matrix then realizes precisely
the preparation used by the canonical check branch. No new reset interpreter is introduced.
-/

namespace FormalRV.Compile.SystemCheckReset

open Matrix FormalRV.PauliRotation
open FormalRV.QEC.Semantics.CanonicalSurgery FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Circuit (MeasBasis)
open PreparationExecution SystemControlled SystemSurgeryQuantum
open scoped BigOperators Kronecker

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a] [DecidableEq a]

/-- The computational zero vector supplied to the existing reset Kraus operators. -/
def zero : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0

theorem zero_density : pureDensity zero = projHalf Z1 false := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pureDensity, zero, projHalf_Z1_false]

omit [Fintype d] [DecidableEq d] in
/-- The two existing partial traces agree exactly for a single check qubit. -/
theorem partialTrace_eq_discard (ρ : Matrix (d × Fin 2) (d × Fin 2) ℂ) :
    partialTrace ρ = discardAncilla ρ := rfl

theorem reindex_deliver (e : d × Fin 2 ≃ a) (ψ : Fin 2 → ℂ)
    (ρ : Matrix (d × Fin 2) (d × Fin 2) ℂ) :
    Matrix.reindex e e (deliver ψ ρ) =
      ∑ old : Fin 2, Matrix.reindex e e (resetKraus ψ old) * Matrix.reindex e e ρ *
        (Matrix.reindex e e (resetKraus ψ old))ᴴ := by
  change Matrix.reindexAlgEquiv ℂ ℂ e (deliver ψ ρ) = _
  simp only [deliver, map_sum, map_mul, Matrix.reindexAlgEquiv_apply,
    Matrix.conjTranspose_reindex]

/-- Physical reset replaces only the chosen subsystem; no clean-input premise is needed. -/
theorem placed_reset (e : d × Fin 2 ≃ a) (ρ : Matrix a a ℂ) :
    (∑ old : Fin 2, Matrix.reindex e e (resetKraus zero old) * ρ *
      (Matrix.reindex e e (resetKraus zero old))ᴴ) =
      Matrix.reindex e e
        (discardAncilla (Matrix.reindex e.symm e.symm ρ) ⊗ₖ projHalf Z1 false) := by
  have inverse : Matrix.reindex e e (Matrix.reindex e.symm e.symm ρ) = ρ := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have transported := reindex_deliver e zero (Matrix.reindex e.symm e.symm ρ)
  rw [inverse, deliver_eq_replace, replace, partialTrace_eq_discard, zero_density] at transported
  exact transported.symm

/-- This is the existing Hadamard for X extraction, and identity for Z extraction. -/
noncomputable def preparationUnitary : MeasBasis → Matrix (Fin 2) (Fin 2) ℂ
  | .x => hMat
  | .z => 1

theorem preparationUnitary_zero (basis : MeasBasis) :
    preparationUnitary basis * projHalf Z1 false * (preparationUnitary basis)ᴴ =
      preparation basis := by
  cases basis with
  | x => rfl
  | z => simp [preparationUnitary, preparation]

/-- Reset followed by the actual optional H equals preparation of the retained marginal. -/
theorem placed_reset_preparation (e : d × Fin 2 ≃ a) (basis : MeasBasis)
    (ρ : Matrix a a ℂ) :
    let H := Matrix.reindex e e ((1 : Matrix d d ℂ) ⊗ₖ preparationUnitary basis)
    H * (∑ old : Fin 2, Matrix.reindex e e (resetKraus zero old) * ρ *
      (Matrix.reindex e e (resetKraus zero old))ᴴ) * Hᴴ =
        Matrix.reindex e e
          (discardAncilla (Matrix.reindex e.symm e.symm ρ) ⊗ₖ preparation basis) := by
  dsimp only
  rw [placed_reset, Matrix.conjTranspose_reindex]
  change Matrix.reindexAlgEquiv ℂ ℂ e _ * Matrix.reindexAlgEquiv ℂ ℂ e _ *
      Matrix.reindexAlgEquiv ℂ ℂ e _ = Matrix.reindexAlgEquiv ℂ ℂ e _
  rw [← map_mul, ← map_mul]
  congr 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, preparationUnitary_zero]

theorem preparation_trace (basis : MeasBasis) : Matrix.trace (preparation basis) = 1 := by
  cases basis with
  | x => norm_num [preparation, reset_hadamard_plus, plusState, Matrix.trace_fin_two]
  | z => simp [preparation, projHalf_Z1_false, Matrix.trace_fin_two]

omit [Fintype d] [DecidableEq d] in
/-- Preparation retains every coherence and branch weight in the other registers. -/
theorem prepared_marginal (basis : MeasBasis) (ρ : Matrix d d ℂ) :
    discardAncilla (ρ ⊗ₖ preparation basis) = ρ := by
  rw [discardAncilla_tensor, preparation_trace, one_smul]

#verify_clean zero_density
#verify_clean partialTrace_eq_discard
#verify_clean reindex_deliver
#verify_clean placed_reset
#verify_clean preparationUnitary_zero
#verify_clean placed_reset_preparation
#verify_clean preparation_trace
#verify_clean prepared_marginal

end FormalRV.Compile.SystemCheckReset
