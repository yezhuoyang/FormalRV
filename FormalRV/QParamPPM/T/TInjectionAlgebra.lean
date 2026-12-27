import FormalRV.QParamPPM.Quarter.QuarterRotGeneral
import FormalRV.Descent.EmitterGadgetSoundness

/-!
# T injection branch algebra on arbitrary full-register operators

The joint observable is `A`, the ancilla X observable is `B`, and the data Pauli is `C`.
Preparation enters through its exact operator identity. The results act on arbitrary matrices
of columns, so applying them to the preparation operator proves all input states together.
The correction controlled by the second measurement is included in each branch.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.TInjectionAlgebra

open Matrix Complex

variable {D : Nat} {N : Type}

theorem BA_apply {A B C : Matrix (Fin D) (Fin D) ℂ} {W : Matrix (Fin D) N ℂ}
    (c s : ℂ) (hA : A * A = 1) (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hT : B * W = (c ^ 2 - s ^ 2) • W + (2 * c * s * I) • (C * (A * W))) :
    B * (A * W) = -((c ^ 2 - s ^ 2) • (A * W)) -
      (2 * c * s * I) • (C * W) := by
  have hBA : B * A = -(A * B) := by rw [hAB]; exact (neg_neg _).symm
  have key : A * (C * (A * W)) = C * W := by
    rw [← Matrix.mul_assoc A C (A * W), ← hCA, Matrix.mul_assoc C A (A * W),
      ← Matrix.mul_assoc A A W, hA, Matrix.one_mul]
  rw [← Matrix.mul_assoc B A W, hBA, Matrix.neg_mul, Matrix.mul_assoc A B W, hT,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, key]
  module

theorem branch_00 {A B C : Matrix (Fin D) (Fin D) ℂ} {W : Matrix (Fin D) N ℂ}
    (c s : ℂ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hA : A * A = 1) (hC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hT : B * W = (c ^ 2 - s ^ 2) • W + (2 * c * s * I) • (C * (A * W))) :
    c • ((1 + B) * ((1 + A) * W)) =
      (c • 1 - (s * I) • C) * ((1 + B) * W) := by
  have hBA := BA_apply c s hA hAB hCA hT
  have hCC : ∀ V : Matrix (Fin D) N ℂ, C * (C * V) = V := by
    intro V; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, hT, hBA, hCC]
  match_scalars <;> ring_nf
  all_goals
    try simp only [Complex.I_sq, Complex.I_pow_three]
    solve
    | ring
    | linear_combination c * hcs
    | linear_combination -c * hcs
    | linear_combination s * hcs
    | linear_combination -s * hcs
    | linear_combination (I * c) * hcs
    | linear_combination -(I * c) * hcs
    | linear_combination (I * s) * hcs
    | linear_combination -(I * s) * hcs

theorem branch_01 {A B C : Matrix (Fin D) (Fin D) ℂ} {W : Matrix (Fin D) N ℂ}
    (c s : ℂ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hA : A * A = 1) (hC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hT : B * W = (c ^ 2 - s ^ 2) • W + (2 * c * s * I) • (C * (A * W))) :
    s • (C * ((1 - B) * ((1 + A) * W))) =
      I • ((c • 1 - (s * I) • C) * ((1 - B) * W)) := by
  have hBA := BA_apply c s hA hAB hCA hT
  have hCC : ∀ V : Matrix (Fin D) N ℂ, C * (C * V) = V := by
    intro V; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, hT, hBA, hCC]
  match_scalars <;> ring_nf
  all_goals
    try simp only [Complex.I_sq, Complex.I_pow_three]
    solve
    | ring
    | linear_combination c * hcs
    | linear_combination -c * hcs
    | linear_combination s * hcs
    | linear_combination -s * hcs
    | linear_combination (I * c) * hcs
    | linear_combination -(I * c) * hcs
    | linear_combination (I * s) * hcs
    | linear_combination -(I * s) * hcs

theorem branch_10 {A B C : Matrix (Fin D) (Fin D) ℂ} {W : Matrix (Fin D) N ℂ}
    (c s : ℂ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hA : A * A = 1) (hC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hT : B * W = (c ^ 2 - s ^ 2) • W + (2 * c * s * I) • (C * (A * W))) :
    c • ((1 + B) * ((1 - A) * W)) =
      (c • 1 + (s * I) • C) * ((1 + B) * W) := by
  have hBA := BA_apply c s hA hAB hCA hT
  have hCC : ∀ V : Matrix (Fin D) N ℂ, C * (C * V) = V := by
    intro V; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, hT, hBA, hCC]
  match_scalars <;> ring_nf
  all_goals
    try simp only [Complex.I_sq, Complex.I_pow_three]
    solve
    | ring
    | linear_combination c * hcs
    | linear_combination -c * hcs
    | linear_combination s * hcs
    | linear_combination -s * hcs
    | linear_combination (I * c) * hcs
    | linear_combination -(I * c) * hcs
    | linear_combination (I * s) * hcs
    | linear_combination -(I * s) * hcs

theorem branch_11 {A B C : Matrix (Fin D) (Fin D) ℂ} {W : Matrix (Fin D) N ℂ}
    (c s : ℂ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hA : A * A = 1) (hC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hT : B * W = (c ^ 2 - s ^ 2) • W + (2 * c * s * I) • (C * (A * W))) :
    s • (C * ((1 - B) * ((1 - A) * W))) =
      (-I) • ((c • 1 + (s * I) • C) * ((1 - B) * W)) := by
  have hBA := BA_apply c s hA hAB hCA hT
  have hCC : ∀ V : Matrix (Fin D) N ℂ, C * (C * V) = V := by
    intro V; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, hT, hBA, hCC]
  match_scalars <;> ring_nf
  all_goals
    try simp only [Complex.I_sq, Complex.I_pow_three]
    solve
    | ring
    | linear_combination c * hcs
    | linear_combination -c * hcs
    | linear_combination s * hcs
    | linear_combination -s * hcs
    | linear_combination (I * c) * hcs
    | linear_combination -(I * c) * hcs
    | linear_combination (I * s) * hcs
    | linear_combination -(I * s) * hcs

noncomputable def branchAmplitude (c s : ℂ) (o₀ o₁ : Bool) : ℂ :=
  if o₁ then (if o₀ then -I else I) / (2 * s) else 1 / (2 * c)

/-- The actual measurement halves and the second-outcome frame correction are included.
The remaining first-outcome sign is precisely what the emitter's conditional quarter fixes. -/
theorem branch_operator {A B C : Matrix (Fin D) (Fin D) ℂ} {W : Matrix (Fin D) N ℂ}
    (c s : ℂ) (hcs : c ^ 2 + s ^ 2 = 1) (hc : c ≠ 0) (hs : s ≠ 0)
    (hA : A * A = 1) (hC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hT : B * W = (c ^ 2 - s ^ 2) • W + (2 * c * s * I) • (C * (A * W)))
    (o₀ o₁ : Bool) :
    (if o₁ then C else 1) * (FormalRV.PauliRotation.projHalf B o₁ *
        (FormalRV.PauliRotation.projHalf A o₀ * W)) =
      branchAmplitude c s o₀ o₁ •
        ((c • 1 + ((if o₀ then 1 else -1) * s * I) • C) *
          (FormalRV.PauliRotation.projHalf B o₁ * W)) := by
  cases o₀ <;> cases o₁ <;>
    simp only [branchAmplitude, FormalRV.PauliRotation.projHalf, Bool.false_eq_true,
      ite_false, ite_true, one_smul, neg_one_smul, ← sub_eq_add_neg, one_mul, neg_one_mul,
      neg_mul, neg_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.one_mul]
  · rw [← branch_00 c s hcs hA hC hAB hCA hT, smul_smul]
    congr 1
    field_simp
  · have hb := branch_01 c s hcs hA hC hAB hCA hT
    have hx : (c • 1 - (s * I) • C) * ((1 - B) * W) =
        (-I * s) • (C * ((1 - B) * ((1 + A) * W))) := by
      have ht := congrArg (fun V ↦ (-I) • V) hb
      simpa only [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] using! ht.symm
    rw [hx, smul_smul]
    congr 1
    field_simp
    simp [I_sq]
  · rw [← branch_10 c s hcs hA hC hAB hCA hT, smul_smul]
    congr 1
    field_simp
  · have hb := branch_11 c s hcs hA hC hAB hCA hT
    have hx : (c • 1 + (s * I) • C) * ((1 - B) * W) =
        (I * s) • (C * ((1 - B) * ((1 - A) * W))) := by
      have ht := congrArg (fun V ↦ I • V) hb
      simpa only [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul] using! ht.symm
    rw [hx, smul_smul]
    congr 1
    field_simp
    simp [I_sq]

#verify_clean FormalRV.QParamPPM.TInjectionAlgebra.branch_00
#verify_clean FormalRV.QParamPPM.TInjectionAlgebra.branch_01
#verify_clean FormalRV.QParamPPM.TInjectionAlgebra.branch_10
#verify_clean FormalRV.QParamPPM.TInjectionAlgebra.branch_11
#verify_clean FormalRV.QParamPPM.TInjectionAlgebra.branch_operator

open FormalRV.PauliRotation

/-- The emitter's first-outcome quarter rotation corrects the sign on the same Pauli axis.
This is an operator identity before any input matrix is selected. -/
theorem corrected_branch_operator {A B C : Matrix (Fin D) (Fin D) ℂ}
    {W : Matrix (Fin D) N ℂ} (θ : ℝ)
    (hc : (Real.cos θ : ℂ) ≠ 0) (hs : (Real.sin θ : ℂ) ≠ 0)
    (hA : A * A = 1) (hC : C * C = 1)
    (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hT : B * W = ((Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2) • W +
      (2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * I) • (C * (A * W)))
    (o₀ o₁ : Bool) :
    (if o₀ then rotOf (2 * θ) C else 1) *
      ((if o₁ then C else 1) * (projHalf B o₁ * (projHalf A o₀ * W))) =
        branchAmplitude (Real.cos θ) (Real.sin θ) o₀ o₁ •
          (rotOf θ C * (projHalf B o₁ * W)) := by
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [branch_operator _ _ hcs hc hs hA hC hAB hCA hT, Matrix.mul_smul]
  congr 1
  cases o₀ with
  | false => simp [rotOf, neg_smul, ← sub_eq_add_neg]
  | true =>
    have hm : (Real.cos θ : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) +
        ((Real.sin θ : ℂ) * I) • C = rotOf (-θ) C := by
      simp [rotOf, neg_smul, sub_neg_eq_add]
    simp only [ite_true, one_mul, hm]
    rw [← Matrix.mul_assoc, rotOf_mul_same hC, show 2 * θ + -θ = θ by ring]

/-- Negative T rotations are the same positive injection followed by the emitted negative
quarter. This includes the sign fix inside the positive injection. -/
theorem negative_eighth_repair {C : Matrix (Fin D) (Fin D) ℂ} (hC : C * C = 1) :
    rotOf (-(Real.pi / 4)) C * rotOf (Real.pi / 8) C =
      rotOf (-(Real.pi / 8)) C := by
  rw [rotOf_mul_same hC, show -(Real.pi / 4) + Real.pi / 8 = -(Real.pi / 8) by ring]

#verify_clean FormalRV.QParamPPM.TInjectionAlgebra.corrected_branch_operator
#verify_clean FormalRV.QParamPPM.TInjectionAlgebra.negative_eighth_repair

end FormalRV.QParamPPM.TInjectionAlgebra
