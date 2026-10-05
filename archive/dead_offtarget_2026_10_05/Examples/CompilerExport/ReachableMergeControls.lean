import FormalRV.Compile.Validation.ReachableMergeSigns

/-! Outcome-sign controls for redundant canonical merge checks, with arbitrary input matrices. -/
namespace FormalRV.CompilerArtifactTests.ReachableMergeControls

open FormalRV.Compile FormalRV.PauliRotation FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem identity_wrong_sign_dependency :
    (ReachableMergeSigns.checks ([] : List (Matrix D D ℂ)) 1 true false).prod =
      (-1 : ℂ) • (1 : Matrix (D × Fin 2) (D × Fin 2) ℂ) := by
  simp only [ReachableMergeSigns.checks, List.map_nil, List.nil_append, List.prod_cons,
    List.prod_nil, Matrix.mul_one, sgn_true, sgn_false, one_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, X1_inv, Matrix.one_kronecker_one]

/-- A repeated identity target has a -I dependency on this outcome, for every data dimension. -/
theorem identity_wrong_sign_zero (ρ : Matrix D D ℂ) : mergeBranch 1 ρ true false = 0 := by
  apply ReachableMergeSigns.bad_dependency_zero [] 1 ρ (by simp) (by simp)
    true false (ReachableMergeSigns.checks [] 1 true false) (by simp) (-1) (by norm_num)
  exact identity_wrong_sign_dependency

theorem identity_wrong_sign_extracted_zero (ρ : Matrix D D ℂ) :
    extractedMergeBranch 1 ρ true false = 0 := by
  rw [extractedMergeBranch_eq 1 ρ (by simp)]
  exact identity_wrong_sign_zero ρ

/-- The bare check's negative outcome is impossible precisely because the ancilla is |+>. -/
theorem prepared_plus_bare_negative_zero (P ρ : Matrix D D ℂ) (connection : Bool) :
    mergeBranch P ρ connection true = 0 := by simp [mergeBranch_eq]

#verify_clean identity_wrong_sign_dependency
#verify_clean identity_wrong_sign_zero
#verify_clean identity_wrong_sign_extracted_zero
#verify_clean prepared_plus_bare_negative_zero

end FormalRV.CompilerArtifactTests.ReachableMergeControls
