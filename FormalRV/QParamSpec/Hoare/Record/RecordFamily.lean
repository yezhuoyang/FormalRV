import FormalRV.QParamSpec.Hoare.Record.RecordPartition

/-!
# Conditional branches of finite coherent families

This module computes the conditional branches of finite coherent families with arbitrary amplitudes and
repeated basis labels; the branch vectors keep their original scale. The results are
`projector_family`, `branch_vector`, `branch_family`, `branch_sum`, `weighted_branches_classical` and
`select_weighted_branches`. This is an algebraic adapter; the source parser and the conditional row
judgment are separate obligations.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPartition

open scoped BigOperators Classical
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)

theorem projector_family {dim base width : Nat} (h : base + width ≤ dim)
    (m : Fin (2 ^ width)) {I : Type} (s : Finset I) (a : I → ℂ) (f : I → BasisFn) :
    projector dim base width m * (∑ i ∈ s, a i • f_to_vec dim (f i)) =
      ∑ i ∈ s, (if ewWord base width (f i) = m.val then a i else 0) •
        f_to_vec dim (f i) := by
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, projector_basis h]
  split_ifs <;> simp

theorem branch_vector (dim base width : Nat) (m : Fin (2 ^ width))
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    branch dim base width m (v * vᴴ) =
      (projector dim base width m * v) * (projector dim base width m * v)ᴴ := by
  simp only [branch, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem branch_family {dim base width : Nat} (h : base + width ≤ dim)
    (m : Fin (2 ^ width)) {I : Type} (s : Finset I) (a : I → ℂ) (f : I → BasisFn) :
    let v := ∑ i ∈ s, a i • f_to_vec dim (f i)
    let u := ∑ i ∈ s, (if ewWord base width (f i) = m.val then a i else 0) •
      f_to_vec dim (f i)
    branch dim base width m (v * vᴴ) = u * uᴴ := by
  dsimp only
  rw [branch_vector, projector_family h]

theorem branch_sum (dim base width : Nat) (m : Fin (2 ^ width))
    {I : Type} (s : Finset I) (rho : I → DensityMat dim) :
    branch dim base width m (∑ i ∈ s, rho i) = ∑ i ∈ s, branch dim base width m (rho i) := by
  simp only [branch, Matrix.mul_sum, Matrix.sum_mul]

/-- A mixture assembled from recorded branches is classical, even with unequal weights. -/
theorem weighted_branches_classical {dim base width : Nat} (h : base + width ≤ dim)
    (p : Fin (2 ^ width) → ℂ) (rho : Fin (2 ^ width) → DensityMat dim) :
    ClassicalOn dim base width (∑ n, p n • branch dim base width n (rho n)) := by
  unfold ClassicalOn
  apply Finset.sum_congr rfl
  intro m _
  rw [branch_sum]
  simp_rw [branch_smul, branch_branch h]
  simp

/-- Reading a classical branch sum selects its own subnormalized branch, not a normalized ket. -/
theorem select_weighted_branches {dim base width : Nat} (h : base + width ≤ dim)
    (m : Fin (2 ^ width)) (p : Fin (2 ^ width) → ℂ)
    (rho : Fin (2 ^ width) → DensityMat dim) :
    branch dim base width m (∑ n, p n • branch dim base width n (rho n)) =
      p m • branch dim base width m (rho m) := by
  rw [branch_sum]
  simp_rw [branch_smul, branch_branch h]
  simp

#verify_clean projector_family
#verify_clean branch_vector
#verify_clean branch_family
#verify_clean branch_sum
#verify_clean weighted_branches_classical
#verify_clean select_weighted_branches

end FormalRV.QParamSpec.Hoare.RecordPartition
