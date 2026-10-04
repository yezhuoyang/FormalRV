import FormalRV.Compile.Register.EncodedActiveReset

/-! A proper two-dimensional code inside four physical basis states. The negative control
shows why encoded rebinding must use reachable codespace evidence. -/
namespace FormalRV.CompilerArtifactTests.EncodedActiveResetControls

open FormalRV.Compile
open PreparationExecution PreparationObservation EncodedActiveReset
open scoped Matrix

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def E : Matrix (Fin 4) (Fin 2) ℂ := fun i j ↦ if i.val = 2 * j.val then 1 else 0
def ψ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
def outside : Matrix ((Fin 1 × Fin 4) × Fin 4) ((Fin 1 × Fin 4) × Fin 4) ℂ :=
  fun i j ↦ if i = ((0, 1), 0) ∧ j = ((0, 1), 0) then 1 else 0

theorem E_isometry : E.conjTranspose * E = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]

theorem old_decodes_zero : decodePort E (observeOld outside) = 0 := by
  ext i j
  rcases i with ⟨s, i⟩
  rcases j with ⟨t, j⟩
  fin_cases s
  fin_cases t
  fin_cases i <;> fin_cases j <;>
    norm_num [decodePort, encodePort, observeOld, partialTrace, outside, E,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem new_decodes_one :
    decodePort E (observeFresh (deliver (E *ᵥ ψ) outside)) (0, 0) (0, 0) = 1 := by
  rw [deliver_eq_replace]
  norm_num [decodePort, encodePort, observeFresh, replace, partialTrace, pureDensity,
    outside, E, ψ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  decide +kernel

/-- An isometry alone does not justify this equation on inputs outside the old codespace. -/
theorem unrestricted_rebinding_false :
    decodePort E (observeFresh (deliver (E *ᵥ ψ) outside)) ≠
      deliver ψ (decodePort E (observeOld outside)) := by
  intro h
  have he := congrArg (fun M ↦ M (0, 0) (0, 0)) h
  dsimp only at he
  rw [new_decodes_one, old_decodes_zero, deliver_eq_replace] at he
  norm_num [replace, partialTrace, pureDensity] at he

#verify_clean E_isometry
#verify_clean old_decodes_zero
#verify_clean new_decodes_one
#verify_clean unrestricted_rebinding_false

end FormalRV.CompilerArtifactTests.EncodedActiveResetControls
