import FormalRV.QParamPPM.T.TPreparation
import FormalRV.QParamSpec.Basis.ForgetBasis

/-!
# The T injection has the same ancillary channel as a quarter injection

After the two recorded measurements and their corrections, the T-state's unequal X-outcome
probabilities cancel the branch amplitudes. Each remaining branch has weight one half against
the existing Y-state reference channel. The identity is on full-register operators.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.TProjectionBridge

open FormalRV.Framework FormalRV.PauliRotation
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.TPreparation
open FormalRV.QParamPPM.TInjectionAlgebra FormalRV.QParamSpecPPM.Junk
open Matrix Complex

theorem projected_phasePrep (θ : ℝ) (b : Bool) :
    projHalf σx b * phasePrep (2 * θ) =
      ((1 - I) * Complex.exp ((θ : ℂ) * I) *
        (if b then (Real.sin θ : ℂ) else (Real.cos θ : ℂ))) •
          (projHalf σx b * prepY) := by
  have hcs := Complex.cos_sq_add_sin_sq (θ : ℂ)
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [projHalf, phasePrep, prepY, rotation, σx, hMatrix, sMatrix, proj0,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_mul_I,
      Complex.cos_two_mul', Complex.sin_two_mul] <;> ring_nf
  all_goals
    simp only [I_sq, I_pow_three, I_pow_four]
    solve
    | ring
    | linear_combination (Real.sqrt 2 : ℂ) / 4 * hcs
    | linear_combination -(Real.sqrt 2 : ℂ) / 4 * hcs
    | linear_combination (Real.sqrt 2 : ℂ) / 4 * I * hcs
    | linear_combination -(Real.sqrt 2 : ℂ) / 4 * I * hcs

theorem projected_prepT (b : Bool) :
    projHalf σx b * prepT =
      ((1 - I) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I) *
        (if b then (Real.sin (Real.pi / 8) : ℂ) else (Real.cos (Real.pi / 8) : ℂ))) •
          (projHalf σx b * prepY) := by
  rw [prepT_eq_phasePrep]
  exact projected_phasePrep _ _

theorem projected_prepT_pad (dim A : Nat) (hA : A < dim) (b : Bool) :
    projHalf (pad_u dim A σx) b * pad_u dim A prepT =
      ((1 - I) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I) *
        (if b then (Real.sin (Real.pi / 8) : ℂ) else (Real.cos (Real.pi / 8) : ℂ))) •
          (projHalf (pad_u dim A σx) b * pad_u dim A prepY) := by
  have hp : pad_u dim A (projHalf σx b) = projHalf (pad_u dim A σx) b := by
    simp only [projHalf, pad_u_smul, pad_u_add, pad_u_one hA]
  rw [← hp, pad_u_mul_pad_u, projected_prepT, pad_u_smul, ← pad_u_mul_pad_u, hp]

noncomputable def correctedAmplitude (o₀ o₁ : Bool) : ℂ :=
  (if o₁ then (if o₀ then -I else I) else 1) *
    ((1 - I) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I) / 2)

theorem amplitude_cancel (o₀ o₁ : Bool) :
    branchAmplitude (Real.cos (Real.pi / 8)) (Real.sin (Real.pi / 8)) o₀ o₁ *
      ((1 - I) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I) *
        (if o₁ then (Real.sin (Real.pi / 8) : ℂ) else (Real.cos (Real.pi / 8) : ℂ))) =
      correctedAmplitude o₀ o₁ := by
  have hc := eighth_cos_ne_zero
  have hs := eighth_sin_ne_zero
  cases o₀ <;> cases o₁ <;>
    simp only [branchAmplitude, correctedAmplitude, Bool.false_eq_true,
      ite_true, ite_false, one_mul] <;> field_simp <;> ring

theorem correctedAmplitude_norm (o₀ o₁ : Bool) :
    correctedAmplitude o₀ o₁ * star (correctedAmplitude o₀ o₁) = 1 / 2 := by
  have he : Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I) *
      star (Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * I)) = 1 := by
    exact FormalRV.QParamSpec.BasisForget.exp_unit _
  cases o₀ <;> cases o₁ <;>
    simp only [correctedAmplitude, Bool.false_eq_true, ite_true, ite_false, one_mul,
      Complex.star_def, map_mul, map_div₀, map_ofNat, map_sub, map_one,
      Complex.conj_I, map_neg]
  all_goals
    simp only [Complex.star_def] at he
    ring_nf at he ⊢
    simp only [I_sq, I_pow_three, I_pow_four]
    linear_combination he / 2

#verify_clean FormalRV.QParamPPM.TProjectionBridge.projected_phasePrep
#verify_clean FormalRV.QParamPPM.TProjectionBridge.correctedAmplitude_norm

/-- Every corrected T branch has exactly the existing Y-reference ancilla branch. -/
theorem corrected_branch_to_y (dim A : Nat) (hA : A < dim) (C : Square dim)
    (hC : C * C = 1)
    (hCZ : C * pad_u dim A σz = pad_u dim A σz * C)
    (hCX : C * pad_u dim A σx = pad_u dim A σx * C) (o₀ o₁ : Bool) :
    (if o₀ then rotOf (Real.pi / 4) C else 1) *
      ((if o₁ then C else 1) * (projHalf (pad_u dim A σx) o₁ *
        (projHalf (pad_u dim A σz * C) o₀ * pad_u dim A prepT))) =
      correctedAmplitude o₀ o₁ •
        (rotOf (Real.pi / 8) C * (projHalf (pad_u dim A σx) o₁ * pad_u dim A prepY)) := by
  rw [corrected_prepared_branch dim A hA C hC hCZ hCX,
    projected_prepT_pad dim A hA, Matrix.mul_smul, smul_smul, amplitude_cancel]

/-- Full-density branch collapse, allowing arbitrary entanglement with spectator wires. -/
theorem corrected_branch_channel (dim A : Nat) (hA : A < dim) (C : Square dim)
    (hC : C * C = 1)
    (hCZ : C * pad_u dim A σz = pad_u dim A σz * C)
    (hCX : C * pad_u dim A σx = pad_u dim A σx * C)
    (o₀ o₁ : Bool) (ρ : DensityMat dim) :
    conjBy (if o₀ then rotOf (Real.pi / 4) C else 1)
      (conjBy (if o₁ then C else 1)
        (conjBy (projHalf (pad_u dim A σx) o₁)
          (conjBy (projHalf (pad_u dim A σz * C) o₀)
            (conjBy (pad_u dim A prepT) ρ)))) =
      (1 / 2 : ℂ) • conjBy (rotOf (Real.pi / 8) C)
        (conjBy (projHalf (pad_u dim A σx) o₁) (conjBy (pad_u dim A prepY) ρ)) := by
  simp only [← conjBy_mul]
  rw [corrected_branch_to_y dim A hA C hC hCZ hCX, conjBy_smul, correctedAmplitude_norm]

theorem self_comm_rotOf {dim : Nat} (C : Square dim) (θ : ℝ) :
    C * rotOf θ C = rotOf θ C * C := by
  simp only [rotOf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- The two classical corrections can be assembled in either order. This form matches the
generic recorded-channel assembly shared with quarter rotations. -/
theorem corrected_branch_channel_swapped (dim A : Nat) (hA : A < dim) (C : Square dim)
    (hC : C * C = 1)
    (hCZ : C * pad_u dim A σz = pad_u dim A σz * C)
    (hCX : C * pad_u dim A σx = pad_u dim A σx * C)
    (o₀ o₁ : Bool) (ρ : DensityMat dim) :
    conjBy (if o₁ then C else 1)
      (conjBy (if o₀ then rotOf (Real.pi / 4) C else 1)
        (conjBy (projHalf (pad_u dim A σx) o₁)
          (conjBy (projHalf (pad_u dim A σz * C) o₀)
            (conjBy (pad_u dim A prepT) ρ)))) =
      (1 / 2 : ℂ) • conjBy (rotOf (Real.pi / 8) C)
        (conjBy (projHalf (pad_u dim A σx) o₁) (conjBy (pad_u dim A prepY) ρ)) := by
  have hm : (if o₁ then C else 1) * (if o₀ then rotOf (Real.pi / 4) C else 1) =
      (if o₀ then rotOf (Real.pi / 4) C else 1) * (if o₁ then C else 1) := by
    cases o₀ <;> cases o₁ <;> simp [self_comm_rotOf]
  rw [← conjBy_mul, hm, conjBy_mul]
  exact corrected_branch_channel dim A hA C hC hCZ hCX o₀ o₁ ρ

#verify_clean FormalRV.QParamPPM.TProjectionBridge.corrected_branch_channel
#verify_clean FormalRV.QParamPPM.TProjectionBridge.corrected_branch_channel_swapped

end FormalRV.QParamPPM.TProjectionBridge
