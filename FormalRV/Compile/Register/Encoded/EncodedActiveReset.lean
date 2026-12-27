import FormalRV.Compile.CodeBlock.BlockEncoding
import FormalRV.Compile.Execution.Preparation.PreparationObservation

/-!
# Encoded reset and rebinding on the reachable codespace

This module proves encoded reset and rebinding on the reachable codespace. For an isometric encoder
`E`, `decodePort` decodes one port of a joint state; `decode_encode`, `trace_encodePort` and
`decode_trace` relate decoding to encoding and partial trace, and `fresh_correct` shows that decoding
after delivering a fresh encoded resource equals delivering its logical state to the decoded old state.
General encoders need a codespace condition on the old active block (`reconstruct`,
`active_reconstruction`); equality on every physical input is not assumed. `checked_fresh_correct`
states the result for a checked `BlockEncoding.Certificate`.
-/

namespace FormalRV.Compile.EncodedActiveReset

open PreparationExecution PreparationObservation EncodingIsometry
open scoped Matrix Kronecker

variable {P L S : Type*} [Fintype P] [Fintype L] [Fintype S]
  [DecidableEq P] [DecidableEq L] [DecidableEq S]

/-- Full block completeness recovers any supported operator, including off-diagonal blocks. -/
theorem reconstruct (c : BlockEncoding.Certificate P L) (ρ : Matrix P P ℂ)
    (h : ∀ A ∈ c.checks, A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    encodeDensity c.matrix (c.matrix.conjTranspose * ρ * c.matrix) = ρ := by
  have left : ∀ σ : Matrix P P ℂ, (∀ A ∈ c.checks, A * σ = σ) →
      (c.matrix * c.matrix.conjTranspose) * σ = σ := by
    intro σ hs
    funext i j
    exact congrFun (c.projector_fixed (σ.col j) (fun A hA ↦
      congrArg (fun M ↦ M.col j) (hs A hA))) i
  have hl := left ρ (fun A hA ↦ (h A hA).1)
  have hr : ρ * (c.matrix * c.matrix.conjTranspose) = ρ := by
    have hs := left ρ.conjTranspose (fun A hA ↦ by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using!
        congrArg Matrix.conjTranspose (h A hA).2)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using!
      congrArg Matrix.conjTranspose hs
  calc
    _ = (c.matrix * c.matrix.conjTranspose) * ρ * (c.matrix * c.matrix.conjTranspose) := by
      simp only [encodeDensity, Matrix.mul_assoc]
    _ = ρ := by rw [hl, hr]

noncomputable def decodePort (E : Matrix P L ℂ) (ρ : Matrix (S × P) (S × P) ℂ) :
    Matrix (S × L) (S × L) ℂ := encodePort E.conjTranspose ρ

omit [DecidableEq P] in
theorem decode_encode (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (ρ : Matrix (S × L) (S × L) ℂ) : decodePort E (encodePort E ρ) = ρ := by
  have hi : ((1 : Matrix S S ℂ) ⊗ₖ E.conjTranspose) *
      ((1 : Matrix S S ℂ) ⊗ₖ E) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hE, Matrix.one_mul, Matrix.one_kronecker_one]
  simp only [decodePort, encodePort, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (((1 : Matrix S S ℂ) ⊗ₖ E.conjTranspose) * ((1 : Matrix S S ℂ) ⊗ₖ E)) * ρ *
        (((1 : Matrix S S ℂ) ⊗ₖ E.conjTranspose) * ((1 : Matrix S S ℂ) ⊗ₖ E)) := by
      simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hi]; simp

omit [DecidableEq P] in
theorem trace_encodePort (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (ρ : Matrix (S × L) (S × L) ℂ) : Matrix.trace (encodePort E ρ) = Matrix.trace ρ := by
  have hi : ((1 : Matrix S S ℂ) ⊗ₖ E).conjTranspose * ((1 : Matrix S S ℂ) ⊗ₖ E) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hE, Matrix.one_mul, Matrix.one_kronecker_one]
  simpa only [encodeDensity, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    encodePort] using! trace_encode ((1 : Matrix S S ℂ) ⊗ₖ E) hi ρ

omit [DecidableEq P] in
theorem decode_trace (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (ρ : Matrix (S × P) (S × P) ℂ) (hs : encodePort E (decodePort E ρ) = ρ) :
    Matrix.trace (decodePort E ρ) = Matrix.trace ρ := by
  rw [← trace_encodePort E hE (decodePort E ρ), hs]

/-- Rebinding to the fresh encoded ket implements the logical reset on the old active port.
The fresh and discarded storage may initially be entangled with the active register. -/
theorem fresh_correct (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (ψ : L → ℂ) (ρ : Matrix ((S × P) × P) ((S × P) × P) ℂ)
    (hs : encodePort E (decodePort E (observeOld ρ)) = observeOld ρ) :
    decodePort E (observeFresh (deliver (E *ᵥ ψ) ρ)) =
      deliver ψ (decodePort E (observeOld ρ)) := by
  have h := fresh_preparation_encoding E hE ψ (decodePort E (observeOld ρ)) ρ hs.symm
  rw [h, decode_encode E hE]

/-- M1's complete block certificate discharges the active-block reconstruction premise. -/
theorem active_reconstruction (c : BlockEncoding.Certificate P L)
    (ρ : Matrix (S × P) (S × P) ℂ)
    (h : ∀ A ∈ (BlockEncoding.pair (BlockEncoding.identity S) c).checks,
      A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    encodePort c.matrix (decodePort c.matrix ρ) = ρ := by
  have hr := reconstruct (BlockEncoding.pair (BlockEncoding.identity S) c) ρ h
  simpa only [BlockEncoding.pair, BlockEncoding.identity, encodeDensity, encodePort, decodePort,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose] using! hr

theorem checked_fresh_correct (c : BlockEncoding.Certificate P L) (ψ : L → ℂ)
    (ρ : Matrix ((S × P) × P) ((S × P) × P) ℂ)
    (h : ∀ A ∈ (BlockEncoding.pair (BlockEncoding.identity S) c).checks,
      A * observeOld ρ = observeOld ρ ∧ observeOld ρ * A.conjTranspose = observeOld ρ) :
    decodePort c.matrix (observeFresh (deliver (c.matrix *ᵥ ψ) ρ)) =
      deliver ψ (decodePort c.matrix (observeOld ρ)) :=
  fresh_correct c.matrix c.isometry ψ ρ (active_reconstruction c _ h)

#verify_clean reconstruct
#verify_clean decode_encode
#verify_clean trace_encodePort
#verify_clean decode_trace
#verify_clean fresh_correct
#verify_clean active_reconstruction
#verify_clean checked_fresh_correct

end FormalRV.Compile.EncodedActiveReset
