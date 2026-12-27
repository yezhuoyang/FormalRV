import FormalRV.Compile.Execution.ExecutionEncoding

/-!
# Exact finite encoders with signed or complex amplitudes

The positive orbit encoder is useful for CSS codes but cannot express the relative phases of a general
stabilizer code. This module's certificate checks a Gaussian-integer Gram matrix before normalizing
(`Witness`, `check`); no isometry or channel equality is supplied by the producer. An accepted `Certificate`
gives an isometry (`Certificate.isometry`) and intertwining and fixed-point laws (`intertwines`,
`intertwines_right`, `fixed`, `fixed_right`), and existing execution transport lemmas can consume the
resulting matrix directly.
-/

namespace FormalRV.Compile.ExactMatrixEncoder

open EncodingIsometry

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

structure Witness (P L : Type*) where
  normSquared : Nat
  amplitudes : Matrix P L GaussianInt

def check (w : Witness P L) : Bool :=
  decide (0 < w.normSquared ∧
    w.amplitudes.conjTranspose * w.amplitudes = (w.normSquared : GaussianInt) • 1)

structure Certificate (P L : Type*) [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] where
  witness : Witness P L
  accepted : check witness = true

noncomputable def Witness.matrix (w : Witness P L) : Matrix P L ℂ :=
  normalization (Fin w.normSquared) • w.amplitudes.map GaussianInt.toComplex

noncomputable abbrev Certificate.matrix (c : Certificate P L) := c.witness.matrix

theorem Certificate.isometry (c : Certificate P L) : c.matrix.conjTranspose * c.matrix = 1 := by
  have hv : 0 < c.witness.normSquared ∧
      c.witness.amplitudes.conjTranspose * c.witness.amplitudes =
        (c.witness.normSquared : GaussianInt) • 1 := of_decide_eq_true c.accepted
  haveI : Nonempty (Fin c.witness.normSquared) := ⟨⟨0, hv.1⟩⟩
  have hg := congrArg (Matrix.map · GaussianInt.toComplex) hv.2
  simp only [Matrix.map_mul, ExecutionEncoding.map_adjoint] at hg
  have hg' : (c.witness.amplitudes.map GaussianInt.toComplex).conjTranspose *
      c.witness.amplitudes.map GaussianInt.toComplex = (c.witness.normSquared : ℂ) • 1 := by
    rw [hg]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, Matrix.smul_apply, hij]
  simp only [Witness.matrix, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    hg', smul_smul]
  rw [← mul_assoc, mul_comm (normalization (Fin c.witness.normSquared))]
  have hn := normalization_norm (S := Fin c.witness.normSquared)
  simp only [Fintype.card_fin] at hn
  rw [hn, one_smul]

omit [DecidableEq P] [DecidableEq L] in
/-- Exact arithmetic checks lift to the same complex intertwiner used by execution proofs. -/
theorem intertwines (w : Witness P L) (physical : Matrix P P GaussianInt)
    (logical : Matrix L L GaussianInt)
    (h : physical * w.amplitudes = w.amplitudes * logical) :
    physical.map GaussianInt.toComplex * w.matrix =
      w.matrix * logical.map GaussianInt.toComplex := by
  have hc := congrArg (Matrix.map · GaussianInt.toComplex) h
  simp only [Matrix.map_mul] at hc
  simpa only [Witness.matrix, Matrix.mul_smul, Matrix.smul_mul] using!
    congrArg (fun M ↦ normalization (Fin w.normSquared) • M) hc

omit [DecidableEq P] [DecidableEq L] in
theorem intertwines_right (w : Witness P L) (physical : Matrix P P GaussianInt)
    (logical : Matrix L L GaussianInt)
    (h : w.amplitudes.conjTranspose * physical = logical * w.amplitudes.conjTranspose) :
    w.matrix.conjTranspose * physical.map GaussianInt.toComplex =
      logical.map GaussianInt.toComplex * w.matrix.conjTranspose := by
  have hc := congrArg (Matrix.map · GaussianInt.toComplex) h
  simp only [Matrix.map_mul, ExecutionEncoding.map_adjoint] at hc
  simpa only [Witness.matrix, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul] using!
    congrArg (fun M ↦ star (normalization (Fin w.normSquared)) • M) hc

omit [DecidableEq P] in
theorem fixed (w : Witness P L) (physical : Matrix P P GaussianInt)
    (h : physical * w.amplitudes = w.amplitudes) :
    physical.map GaussianInt.toComplex * w.matrix = w.matrix := by
  have hi := intertwines w physical 1 (by simpa using! h)
  simpa using! hi

omit [DecidableEq P] in
theorem fixed_right (w : Witness P L) (physical : Matrix P P GaussianInt)
    (h : w.amplitudes.conjTranspose * physical = w.amplitudes.conjTranspose) :
    w.matrix.conjTranspose * physical.map GaussianInt.toComplex = w.matrix.conjTranspose := by
  have hi := intertwines_right w physical 1 (by simpa using! h)
  simpa using! hi

#verify_clean Certificate.isometry
#verify_clean intertwines
#verify_clean intertwines_right
#verify_clean fixed
#verify_clean fixed_right

end FormalRV.Compile.ExactMatrixEncoder
