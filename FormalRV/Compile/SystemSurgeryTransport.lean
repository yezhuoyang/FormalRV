import FormalRV.QEC.Semantics.CanonicalSurgery
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
Coordinate transport for the existing canonical projector and check-ancilla instruments.
The same equivalence transports both an observable and its input density matrix. These rules
change only coordinates; they introduce no gate semantics, decoder contract, or physical claim.
The sequence rule preserves the listed execution order and every recorded branch outcome.
-/

namespace FormalRV.Compile.SystemSurgeryTransport

open Matrix FormalRV.PauliRotation FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Semantics.CanonicalSurgery

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- A change of basis labels transports the same signed projector and outcome. -/
theorem reindex_projHalf (coordinate : d ≃ e) (P : Matrix d d ℂ) (b : Bool) :
    Matrix.reindex coordinate coordinate (projHalf P b) =
      projHalf (Matrix.reindex coordinate coordinate P) b := by
  change Matrix.reindexAlgEquiv ℂ ℂ coordinate (projHalf P b) =
    projHalf (Matrix.reindexAlgEquiv ℂ ℂ coordinate P) b
  simp only [projHalf_norm, map_smul, map_add, map_one]

/-- Transport both the state and observable, retaining the full projector branch. -/
theorem reindex_projectorBranch (coordinate : d ≃ e) (P ρ : Matrix d d ℂ) (b : Bool) :
    Matrix.reindex coordinate coordinate (projHalf P b * ρ * projHalf P b) =
      projHalf (Matrix.reindex coordinate coordinate P) b *
        Matrix.reindex coordinate coordinate ρ *
          projHalf (Matrix.reindex coordinate coordinate P) b := by
  change Matrix.reindexAlgEquiv ℂ ℂ coordinate (projHalf P b * ρ * projHalf P b) = _
  simp only [map_mul, Matrix.reindexAlgEquiv_apply, reindex_projHalf]

omit [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] in
/-- Hermiticity is preserved by the same index equivalence on rows and columns. -/
theorem reindex_hermitian (coordinate : d ≃ e) (P : Matrix d d ℂ)
    (hP : P.conjTranspose = P) :
    (Matrix.reindex coordinate coordinate P).conjTranspose =
      Matrix.reindex coordinate coordinate P := by
  rw [Matrix.conjTranspose_reindex, hP]

/-- The existing ideal extraction branch commutes with a change of target coordinates. -/
theorem reindex_extractCheck (coordinate : d ≃ e) (P ρ : Matrix d d ℂ)
    (hP : P.conjTranspose = P) (b : Bool) :
    Matrix.reindex coordinate coordinate (extractCheck P ρ b) =
      extractCheck (Matrix.reindex coordinate coordinate P)
        (Matrix.reindex coordinate coordinate ρ) b := by
  rw [extractCheck_eq P ρ hP,
    extractCheck_eq _ _ (reindex_hermitian coordinate P hP)]
  exact reindex_projectorBranch coordinate P ρ b

/-- A whole ordered list of existing extraction branches transports without changing outcomes.
An empty list transports only the incoming state. -/
theorem reindex_extractChecks (coordinate : d ≃ e)
    (checks : List (Matrix d d ℂ × Bool)) (ρ : Matrix d d ℂ)
    (hchecks : ∀ check ∈ checks, check.1.conjTranspose = check.1) :
    Matrix.reindex coordinate coordinate
        (checks.foldl (fun state check ↦ extractCheck check.1 state check.2) ρ) =
      (checks.map (fun check ↦ (Matrix.reindex coordinate coordinate check.1, check.2))).foldl
        (fun state check ↦ extractCheck check.1 state check.2)
        (Matrix.reindex coordinate coordinate ρ) := by
  induction checks generalizing ρ with
  | nil => rfl
  | cons check checks ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (extractCheck check.1 ρ check.2)
        (fun next member ↦ hchecks next (List.mem_cons_of_mem check member))]
      rw [reindex_extractCheck coordinate check.1 ρ (hchecks check (List.mem_cons_self ..))]

#verify_clean reindex_projHalf
#verify_clean reindex_projectorBranch
#verify_clean reindex_hermitian
#verify_clean reindex_extractCheck
#verify_clean reindex_extractChecks

end FormalRV.Compile.SystemSurgeryTransport
