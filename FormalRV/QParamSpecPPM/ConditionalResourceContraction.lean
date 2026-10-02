import FormalRV.QParamSpecPPM.ConditionalApproximation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Sharp operator-norm bounds for channels guarded by an untouched classical record.
The two output branches have orthogonal support, so the bound is their maximum.
No positivity restriction is placed on the input matrix. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace FormalRV.QParamSpecPPM.ConditionalResourceContraction

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.ConditionalCapsule
open FormalRV.QParamPPM.MeasureResetCore
open scoped Matrix.Norms.L2Operator MatrixOrder

section
variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]
open scoped CStarAlgebra

/-- A supported operator is bounded by the same scalar on its supporting subspace. -/
theorem supported_square_le (P A : 𝔄) (c : ℝ)
    (hP : P * P = P) (hPs : star P = P) (hAP : A * P = A)
    (_hc : 0 ≤ c) (hA : ‖A‖ ≤ c) : star A * A ≤ c ^ 2 • P := by
  have hn : ‖star A * A‖ ≤ c ^ 2 := by
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg A]
  have ho := (CStarAlgebra.norm_le_iff_le_algebraMap (star A * A)
    (sq_nonneg c) (star_mul_self_nonneg A)).mp hn
  have hp := star_left_conjugate_le_conjugate ho P
  have he : star P * (star A * A) * P = star A * A := by
    calc
      _ = star (A * P) * (A * P) := by simp only [StarMul.star_mul, mul_assoc]
      _ = _ := by rw [hAP]
  rw [he] at hp
  simpa only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
    mul_one, hPs, hP] using hp

/-- Orthogonal matrix blocks retain a common operator-norm bound when assembled. -/
theorem supported_add_bound (P Q A B : 𝔄) (c : ℝ)
    (hP : P * P = P) (hQ : Q * Q = Q) (hPs : star P = P) (hQs : star Q = Q)
    (hPQ : P * Q = 0) (hsum : P + Q = 1)
    (hA : P * A * P = A) (hB : Q * B * Q = B)
    (hc : 0 ≤ c) (ha : ‖A‖ ≤ c) (hb : ‖B‖ ≤ c) : ‖A + B‖ ≤ c := by
  have hAr : A * P = A := by
    calc
      _ = (P * A * P) * P := by rw [hA]
      _ = P * A * P := by rw [mul_assoc, hP]
      _ = A := hA
  have hAl : P * A = A := by
    calc
      _ = P * (P * A * P) := by rw [hA]
      _ = P * A * P := by simp only [← mul_assoc, hP]
      _ = A := hA
  have hBr : B * Q = B := by
    calc
      _ = (Q * B * Q) * Q := by rw [hB]
      _ = Q * B * Q := by rw [mul_assoc, hQ]
      _ = B := hB
  have hBl : Q * B = B := by
    calc
      _ = Q * (Q * B * Q) := by rw [hB]
      _ = Q * B * Q := by simp only [← mul_assoc, hQ]
      _ = B := hB
  have hAst : star A * P = star A := by
    simpa only [StarMul.star_mul, hPs] using congrArg star hAl
  have hab : star A * B = 0 := by
    calc
      _ = (star A * P) * (Q * B) := by rw [hAst, hBl]
      _ = star A * (P * Q) * B := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ]; simp
  have hba : star B * A = 0 := by
    simpa only [StarMul.star_mul, star_star, star_zero] using congrArg star hab
  have he : star (A + B) * (A + B) = star A * A + star B * B := by
    simp only [star_add, add_mul, mul_add, hab, hba, add_zero, zero_add]
  have ho := add_le_add (supported_square_le P A c hP hPs hAr hc ha)
    (supported_square_le Q B c hQ hQs hBr hc hb)
  have heq : c ^ 2 • P + c ^ 2 • Q = algebraMap ℝ 𝔄 (c ^ 2) := by
    calc
      _ = c ^ 2 • (P + Q) := (smul_add (c ^ 2) P Q).symm
      _ = _ := by rw [hsum, Algebra.algebraMap_eq_smul_one]
  rw [heq, ← he] at ho
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg c)
    (star_mul_self_nonneg (A + B))).mpr ho
  rw [CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg (A + B)]

end

/-- The actual record projectors form complementary orthogonal blocks. -/
theorem branch_add_bound {dim r : Nat} (hr : r < dim) (A B : DensityMat dim)
    (hA : SuppAt dim r true A) (hB : SuppAt dim r false B)
    (c : ℝ) (hc : 0 ≤ c) (ha : ‖A‖ ≤ c) (hb : ‖B‖ ≤ c) : ‖A + B‖ ≤ c := by
  letI : CStarAlgebra (Square dim) := {}
  apply supported_add_bound (BaseUCom.proj r dim true) (BaseUCom.proj r dim false)
    A B c (proj_mul_proj_self dim r true) (proj_mul_proj_self dim r false)
    (BaseUCom.proj_conjTranspose r dim true) (BaseUCom.proj_conjTranspose r dim false)
    (proj_mul_proj_ne dim r false) ?_ hA hB hc ha hb
  change pad_u dim r proj1 + pad_u dim r proj0 = 1
  rw [add_comm, ← pad_u_add, proj0_add_proj1_eq_id, pad_u_id hr]

/-- Locality at the record is precisely what keeps the taken output in its branch. -/
theorem support_of_local {dim r : Nat} {J : DensityMat dim → DensityMat dim}
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) J)
    {σ : DensityMat dim} (hσ : SuppAt dim r true σ) : SuppAt dim r true (J σ) := by
  have h := hlocal σ
  simpa only [BaseUCom.proj_conjTranspose, suppAt_keep hσ] using h

/-- Guarding a contractive local resource channel is still contractive. -/
theorem conditional_bound {dim r : Nat} {J : DensityMat dim → DensityMat dim}
    (hr : r < dim) (hlocal : ResourceLocal (BaseUCom.proj r dim true) J)
    (hJ : ∀ σ, ‖J σ‖ ≤ ‖σ‖) (σ : DensityMat dim) : ‖conditionalJ r J σ‖ ≤ ‖σ‖ := by
  apply branch_add_bound hr _ _
    (support_of_local hlocal (suppAt_of_proj dim r true σ))
    (suppAt_of_proj dim r false σ) _ (norm_nonneg _)
  · exact (hJ _).trans (ConditionalApproximation.projected_norm dim r true σ)
  · exact ConditionalApproximation.projected_norm dim r false σ

/-- A conditional local channel has Lipschitz factor `max B 1`, including the skipped branch.
This proof needs no linearity premise on the child channel. -/
theorem conditional_lipschitz {dim r : Nat} {J : DensityMat dim → DensityMat dim}
    {B : ℝ} (hr : r < dim) (hB : 0 ≤ B)
    (hlocal : ResourceLocal (BaseUCom.proj r dim true) J)
    (hJ : ∀ σ τ, ‖J σ - J τ‖ ≤ B * ‖σ - τ‖) (σ τ : DensityMat dim) :
    ‖conditionalJ r J σ - conditionalJ r J τ‖ ≤ max B 1 * ‖σ - τ‖ := by
  have hsub (b : Bool) :
      BaseUCom.proj r dim b * σ * BaseUCom.proj r dim b -
          BaseUCom.proj r dim b * τ * BaseUCom.proj r dim b =
        BaseUCom.proj r dim b * (σ - τ) * BaseUCom.proj r dim b := by
    simp only [mul_sub, sub_mul]
  have hs := support_of_local hlocal (suppAt_of_proj dim r true σ)
  have ht := support_of_local hlocal (suppAt_of_proj dim r true τ)
  have hsupport : SuppAt dim r true
      (J (BaseUCom.proj r dim true * σ * BaseUCom.proj r dim true) -
        J (BaseUCom.proj r dim true * τ * BaseUCom.proj r dim true)) := by
    change BaseUCom.proj r dim true * (_ - _) * BaseUCom.proj r dim true = _
    rw [mul_sub, sub_mul, hs, ht]
  unfold conditionalJ
  rw [add_sub_add_comm, hsub false]
  apply branch_add_bound hr _ _ hsupport (suppAt_of_proj dim r false (σ - τ)) _
    (mul_nonneg (le_trans zero_le_one (le_max_right B 1)) (norm_nonneg _))
  · apply (hJ _ _).trans
    rw [hsub true]
    exact (mul_le_mul_of_nonneg_left
      (ConditionalApproximation.projected_norm dim r true (σ - τ)) hB).trans
      (mul_le_mul_of_nonneg_right (le_max_left B 1) (norm_nonneg _))
  · exact (ConditionalApproximation.projected_norm dim r false (σ - τ)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right B 1))

#verify_clean supported_square_le
#verify_clean supported_add_bound
#verify_clean branch_add_bound
#verify_clean support_of_local
#verify_clean conditional_bound
#verify_clean conditional_lipschitz

end FormalRV.QParamSpecPPM.ConditionalResourceContraction
