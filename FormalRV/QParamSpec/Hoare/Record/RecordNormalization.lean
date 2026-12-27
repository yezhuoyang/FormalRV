import FormalRV.QParamSpec.Hoare.Record.RecordFamily

/-!
# Subnormalized branches and normalized state descriptions

This module proves that subnormalized conditional branches and normalized state descriptions agree when
the branch weight is nonzero (`branch_eq_iff_rescaled`, `branch_eq_iff_born_and_normalized`,
`branch_eq_scaled_ket_iff`). The unnormalized equation stays meaningful at zero weight
(`zero_weight_branch`) and for arbitrary amplitude families. No probability or normalization is inferred
from a source ket.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPartition

open scoped Classical
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb)
open FormalRV.QParamSpec.BasisRail (strideWires)

/-- Multiplying a ket by a real square root supplies the stated density weight. -/
theorem density_sqrt_weight {dim : Nat} (p : ℝ) (hp : 0 ≤ p)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    ((Real.sqrt p : ℂ) • v) * ((Real.sqrt p : ℂ) • v)ᴴ = (p : ℂ) • (v * vᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hs : (Real.sqrt p : ℂ) * star (Real.sqrt p : ℂ) = (p : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt hp]
  rw [hs]

/-- Nonzero weights can be divided out; zero branches do not require division. -/
theorem branch_eq_iff_rescaled {dim base width : Nat} (m : Fin (2 ^ width))
    (rho sigma : DensityMat dim) (p : ℂ) (hp : p ≠ 0) :
    branch dim base width m rho = p • sigma ↔
      p⁻¹ • branch dim base width m rho = sigma := by
  constructor
  · intro h
    rw [h, smul_smul, inv_mul_cancel₀ hp, one_smul]
  · intro h
    rw [← h, smul_smul, mul_inv_cancel₀ hp, one_smul]

/-- A unit-trace conditional target determines both the Born weight and normalized branch. -/
theorem branch_eq_iff_born_and_normalized {dim base width : Nat} (m : Fin (2 ^ width))
    (rho sigma : DensityMat dim) (p : ℂ) (hp : p ≠ 0) (hs : Matrix.trace sigma = 1) :
    branch dim base width m rho = p • sigma ↔
      bandReadsProb dim (strideWires base 1 width) m.val rho = p ∧
        p⁻¹ • branch dim base width m rho = sigma := by
  constructor
  · intro h
    exact ⟨born_weight_of_normalized_branch m rho sigma p h hs,
      (branch_eq_iff_rescaled m rho sigma p hp).mp h⟩
  · intro h
    exact (branch_eq_iff_rescaled m rho sigma p hp).mpr h.2

/-- Scaling a branch ket in source agrees with the corresponding density equation. -/
theorem branch_eq_scaled_ket_iff {dim base width : Nat} (m : Fin (2 ^ width))
    (rho : DensityMat dim) (p : ℝ) (hp : 0 ≤ p)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    branch dim base width m rho =
        ((Real.sqrt p : ℂ) • v) * ((Real.sqrt p : ℂ) • v)ᴴ ↔
      branch dim base width m rho = (p : ℂ) • (v * vᴴ) := by
  rw [density_sqrt_weight p hp]

/-- The zero coefficient specifies a zero branch, including for an unnormalized target. -/
theorem zero_weight_branch {dim base width : Nat} (m : Fin (2 ^ width))
    (rho sigma : DensityMat dim) (h : branch dim base width m rho = (0 : ℂ) • sigma) :
    branch dim base width m rho = 0 ∧
      bandReadsProb dim (strideWires base 1 width) m.val rho = 0 := by
  have hz : branch dim base width m rho = 0 := by simpa using! h
  exact ⟨hz, by rw [← branch_trace, hz, Matrix.trace_zero]⟩

#verify_clean density_sqrt_weight
#verify_clean branch_eq_iff_rescaled
#verify_clean branch_eq_iff_born_and_normalized
#verify_clean branch_eq_scaled_ket_iff
#verify_clean zero_weight_branch

end FormalRV.QParamSpec.Hoare.RecordPartition
