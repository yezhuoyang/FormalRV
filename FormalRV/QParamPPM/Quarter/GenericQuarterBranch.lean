import FormalRV.QParamPPM.Quarter.GenericQuarterChannel

/-!
# Generic quarter branches and their physical resource instance

The data operator may act on any number of wires. Its only physical assumptions are involution
and commutation with the resource operations. Every branch identity holds on arbitrary square
matrices, so spectator entanglement requires no additional argument.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericQuarterChannel

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamSpecPPM.Junk
open FormalRV.PauliRotation
open Matrix

/-- A rational-coefficient phase representative of the positive quarter rotation. -/
noncomputable def quarterOp {dim : Nat} (C : Square dim) : Square dim :=
  ((1 + Complex.I) / 2) • (1 - Complex.I • C)

theorem quarterOp_scale {dim : Nat} (C : Square dim) :
    1 - Complex.I • C = (1 - Complex.I) • quarterOp C := by
  unfold quarterOp
  rw [smul_smul]
  have h : (1 - Complex.I) * ((1 + Complex.I) / 2) = 1 := by
    ring_nf
    norm_num [Complex.I_sq]
  rw [h, one_smul]

theorem quarterOp_channel {dim : Nat} (C : Square dim) (ρ : DensityMat dim) :
    conjBy (quarterOp C) ρ = conjBy (rotOf (Real.pi / 4) C) ρ := by
  have hr : rotOf (Real.pi / 4) C =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 - Complex.I • C) := by
    simp only [rotOf, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    module
  have ha : ((1 + Complex.I) / 2) * star ((1 + Complex.I) / 2) = 1 / 2 := by
    rw [Complex.star_def, Complex.mul_conj]
    norm_num [Complex.normSq_apply]
  have hs : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
      star (((Real.sqrt 2 / 2 : ℝ) : ℂ)) = 1 / 2 := by
    have hsqrt : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2) = 1 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hsqrt]
    norm_num
  rw [quarterOp, hr, conjBy_smul, conjBy_smul, ha, hs]

theorem chosen_mul {dim : Nat} (C : Square dim) (hC : C * C = 1) (b b' : Bool) :
    chosen C b' * chosen C b = chosen C (b != b') := by
  cases b <;> cases b' <;> simp [chosen, hC]

/-- The existing four abstract branches, with their normalization and exact scalar retained. -/
theorem quarter_branch_operator {dim : Nat} (A B C W : Square dim)
    (hA : A * A = 1) (hC : C * C = 1) (hAB : A * B = -(B * A))
    (hCA : C * A = A * C) (hY : B * W = Complex.I • (C * (A * W)))
    (b b' : Bool) :
    ∃ c : ℂ, c * star c = 1 / 2 ∧
      chosen C (b != b') * (halfProj dim (signOf b') B *
        (halfProj dim (signOf b) A * W)) =
          c • (quarterOp C * (halfProj dim (signOf b') B * W)) := by
  have hU := quarterOp_scale C
  have hff : chosen C (false != false) = 1 := rfl
  have hft : chosen C (false != true) = C := rfl
  have htf : chosen C (true != false) = C := rfl
  have htt : chosen C (true != true) = 1 := rfl
  cases b <;> cases b'
  · refine ⟨(1 - Complex.I) / 2, branch_scalar_a, ?_⟩
    simp only [hff,
      halfProj, signOf_false, one_smul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [QuarterRotGeneral.branch_00 hA hC hAB hCA hY, hU, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · refine ⟨Complex.I * (1 - Complex.I) / 2, branch_scalar_b, ?_⟩
    simp only [hft,
      halfProj, signOf_false, signOf_true, one_smul, neg_one_smul,
      ← sub_eq_add_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [QuarterRotGeneral.branch_01 hA hC hAB hCA hY, smul_smul, hU,
      Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · refine ⟨Complex.I * (1 - Complex.I) / 2, branch_scalar_b, ?_⟩
    simp only [htf,
      halfProj, signOf_false, signOf_true, one_smul, neg_one_smul,
      ← sub_eq_add_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [QuarterRotGeneral.branch_10 hA hC hAB hCA hY, smul_smul, hU,
      Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · refine ⟨(1 - Complex.I) / 2, branch_scalar_a, ?_⟩
    simp only [htt,
      halfProj, signOf_true, neg_one_smul, ← sub_eq_add_neg,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [QuarterRotGeneral.branch_11 hA hC hAB hCA hY, hU, Matrix.smul_mul, smul_smul]
    congr 1
    ring

theorem quarter_branch_channel {dim : Nat} (A B C W : Square dim)
    (hA : A * A = 1) (hC : C * C = 1) (hAB : A * B = -(B * A))
    (hCA : C * A = A * C) (hY : B * W = Complex.I • (C * (A * W)))
    (b b' : Bool) (ρ : DensityMat dim) :
    conjBy (chosen C b') (conjBy (chosen C b)
      (conjBy (halfProj dim (signOf b') B)
        (conjBy (halfProj dim (signOf b) A) (conjBy W ρ)))) =
      (1 / 2 : ℂ) • conjBy (rotOf (Real.pi / 4) C)
        (conjBy (halfProj dim (signOf b') B) (conjBy W ρ)) := by
  obtain ⟨c, hc, h⟩ := quarter_branch_operator A B C W hA hC hAB hCA hY b b'
  rw [← conjBy_mul (chosen C b'), chosen_mul C hC]
  simp only [← conjBy_mul]
  rw [h, conjBy_smul, hc, conjBy_mul, quarterOp_channel]
  rw [← conjBy_mul]

theorem CommutesAt.mul {dim r : Nat} {C D : Square dim}
    (hC : CommutesAt C r) (hD : CommutesAt D r) : CommutesAt (C * D) r := by
  intro V
  rw [Matrix.mul_assoc, hD, ← Matrix.mul_assoc, hC, Matrix.mul_assoc]

theorem CommutesAt.halfProj {dim r : Nat} {C : Square dim}
    (hC : CommutesAt C r) (s : ℂ) : CommutesAt (QuarterRotEncapsulation.halfProj dim s C) r :=
  fun V ↦ halfProj_comm s (hC V)

theorem CommutesAt.rotOf {dim r : Nat} {C : Square dim}
    (hC : CommutesAt C r) (θ : ℝ) : CommutesAt (PauliRotation.rotOf θ C) r := by
  intro V
  simp only [FormalRV.PauliRotation.rotOf, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hC V]

theorem physical_relations {dim A : Nat} (hA : A < dim) (C : Square dim)
    (hC : C * C = 1) (hc : CommutesAt C A) :
    let J := pad_u dim A σz * C
    J * J = 1 ∧ J * pad_u dim A σx = -(pad_u dim A σx * J) ∧
      C * J = J * C ∧ pad_u dim A σx * pad_u dim A prepY =
        Complex.I • (C * (J * pad_u dim A prepY)) := by
  dsimp only
  have hCA : C * (pad_u dim A σz * C) = (pad_u dim A σz * C) * C := by
    rw [← Matrix.mul_assoc, hc σz]
  refine ⟨?_, ?_, hCA, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hc σz,
      Matrix.mul_assoc, hC, Matrix.mul_one, pad_u_σz_sq hA]
  · rw [Matrix.mul_assoc, hc σx, ← Matrix.mul_assoc, pad_u_mul_pad_u]
    rw [← Matrix.mul_assoc, pad_u_mul_pad_u, σx_mul_σz_eq_neg,
      pad_u_neg, Matrix.neg_mul]
    exact (neg_neg _).symm
  · have h : C * ((pad_u dim A σz * C) * pad_u dim A prepY) =
        pad_u dim A σz * pad_u dim A prepY := by
      rw [← Matrix.mul_assoc, hCA]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc C C, hC, Matrix.one_mul]
    rw [h, pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_prepY, pad_u_smul]

end FormalRV.QParamPPM.GenericQuarterChannel

#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.quarterOp_channel
#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.quarter_branch_channel
#verify_clean FormalRV.QParamPPM.GenericQuarterChannel.physical_relations
