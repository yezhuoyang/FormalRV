import FormalRV.Compile.Code.EncodingCompleteness

/-! Complete encoding of all bilaterally supported density matrices and linear operators. -/

namespace FormalRV.Compile.EncodingCompletenessDensity

open FormalRV.QParamQEC.Syntax
open CodeInterpretation SignedPauliMatrix EncodingIsometry EncodingCompleteness
open scoped Matrix

theorem left_projector_fixed (c : EncodingCompleteness.Certificate code)
    (ρ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ)
    (h : ∀ op ∈ code.stabs, signedMatrix code.n (denseOper code.n op) * ρ = ρ) :
    (c.encoder.matrix * c.encoder.matrix.conjTranspose) * ρ = ρ := by
  funext i j
  have hv : Codespace code (ρ.col j) := by
    intro op hop
    exact congrArg (fun M ↦ M.col j) (h op hop)
  exact congrFun (c.projector_fixed (ρ.col j) hv) i

theorem right_projector_fixed (c : EncodingCompleteness.Certificate code)
    (ρ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ)
    (h : ∀ op ∈ code.stabs, ρ * (signedMatrix code.n (denseOper code.n op)).conjTranspose = ρ) :
    ρ * (c.encoder.matrix * c.encoder.matrix.conjTranspose) = ρ := by
  have hstar : ∀ op ∈ code.stabs,
      signedMatrix code.n (denseOper code.n op) * ρ.conjTranspose = ρ.conjTranspose := by
    intro op hop
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (h op hop)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (left_projector_fixed c ρ.conjTranspose hstar)

def Supported (code : CodeBlock) (ρ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ) : Prop :=
  ∀ op ∈ code.stabs, signedMatrix code.n (denseOper code.n op) * ρ = ρ ∧
    ρ * (signedMatrix code.n (denseOper code.n op)).conjTranspose = ρ

/-- Exact logical decoding followed by encoding recovers every operator supported on the code. -/
theorem reconstruct (c : EncodingCompleteness.Certificate code)
    (ρ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ) (h : Supported code ρ) :
    encodeDensity c.encoder.matrix (c.encoder.matrix.conjTranspose * ρ * c.encoder.matrix) = ρ := by
  have hl := left_projector_fixed c ρ (fun op hop ↦ (h op hop).1)
  have hr := right_projector_fixed c ρ (fun op hop ↦ (h op hop).2)
  calc
    _ = (c.encoder.matrix * c.encoder.matrix.conjTranspose) * ρ *
        (c.encoder.matrix * c.encoder.matrix.conjTranspose) := by
      simp only [encodeDensity, Matrix.mul_assoc]
    _ = ρ := by rw [hl, hr]

/-- Completeness holds for arbitrary density matrices, entanglement and off-diagonal operators. -/
theorem density_range_iff (c : EncodingCompleteness.Certificate code)
    (ρ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ) :
    (∃ logical, encodeDensity c.encoder.matrix logical = ρ) ↔ Supported code ρ := by
  constructor
  · rintro ⟨logical, rfl⟩ op hop
    have h := c.encoder.stabilizer op hop
    have hstar := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_mul] at hstar
    constructor
    · exact encoded_fixed c.encoder.matrix _ h logical
    · simp only [encodeDensity, Matrix.mul_assoc, hstar]
  · intro h
    exact ⟨c.encoder.matrix.conjTranspose * ρ * c.encoder.matrix, reconstruct c ρ h⟩

#verify_clean left_projector_fixed
#verify_clean right_projector_fixed
#verify_clean reconstruct
#verify_clean density_range_iff

end FormalRV.Compile.EncodingCompletenessDensity
