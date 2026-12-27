import FormalRV.PauliRotation.Semantics.Core
import FormalRV.Compile.Code.EncodingIsometry

/-!
# Exact symbolic Pauli rotations

This module states the laws of exact symbolic rotations `rotOf θ A`, which use the existing signed
exponential convention: `unitary`, `adjoint`, `trace`, `intertwines`, and `preserves` (a rotation by a
Hermitian operator commuting with a stabilizer `S` keeps an `S`-fixed state fixed). The exponent is
evaluated at execution; resources do not change the unitary or write source records.
-/

namespace FormalRV.Compile.RotationPrimitive

open FormalRV.PauliRotation

noncomputable def angle (negative : Bool) (exponent : Nat) : ℝ :=
  if negative then -(Real.pi / (2 : ℝ) ^ exponent) else Real.pi / (2 : ℝ) ^ exponent

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

theorem intertwines (E : Matrix P L ℂ) (A : Matrix P P ℂ) (B : Matrix L L ℂ)
    (h : A * E = E * B) (θ : ℝ) : rotOf θ A * E = E * rotOf θ B := by
  simp only [rotOf, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h]

omit [Fintype P] in
theorem adjoint (A : Matrix P P ℂ) (h : A.conjTranspose = A) (θ : ℝ) :
    (rotOf θ A).conjTranspose = rotOf (-θ) A := by
  simp only [rotOf, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, h, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_mul, neg_smul,
    sub_neg_eq_add]

theorem unitary (A : Matrix P P ℂ) (hh : A.conjTranspose = A) (hi : A * A = 1) (θ : ℝ) :
    (rotOf θ A).conjTranspose * rotOf θ A = 1 := by
  rw [adjoint A hh, rotOf_mul_same hi, neg_add_cancel, rotOf_zero]

theorem trace (A ρ : Matrix P P ℂ) (hh : A.conjTranspose = A) (hi : A * A = 1) (θ : ℝ) :
    Matrix.trace (rotOf θ A * ρ * (rotOf θ A).conjTranspose) = Matrix.trace ρ := by
  rw [Matrix.trace_mul_comm (rotOf θ A * ρ), ← Matrix.mul_assoc, unitary A hh hi, Matrix.one_mul]

theorem preserves (A S ρ : Matrix P P ℂ) (commutes : S * A = A * S)
    (hermitian : A.conjTranspose = A) (left : S * ρ = ρ) (right : ρ * S = ρ) (θ : ℝ) :
    S * (rotOf θ A * ρ * (rotOf θ A).conjTranspose) =
      rotOf θ A * ρ * (rotOf θ A).conjTranspose ∧
    (rotOf θ A * ρ * (rotOf θ A).conjTranspose) * S =
      rotOf θ A * ρ * (rotOf θ A).conjTranspose := by
  have h (φ : ℝ) : S * rotOf φ A = rotOf φ A * S :=
    (intertwines S A A commutes.symm φ).symm
  constructor
  · calc
      _ = (S * rotOf θ A) * ρ * (rotOf θ A).conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = rotOf θ A * (S * ρ) * (rotOf θ A).conjTranspose := by
        rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [left]
  · rw [adjoint A hermitian]
    calc
      _ = rotOf θ A * ρ * (rotOf (-θ) A * S) := by simp only [Matrix.mul_assoc]
      _ = rotOf θ A * (ρ * S) * rotOf (-θ) A := by
        rw [← h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [right]

#verify_clean intertwines
#verify_clean adjoint
#verify_clean unitary
#verify_clean trace
#verify_clean preserves

end FormalRV.Compile.RotationPrimitive
