import FormalRV.Compile.CodeBlock.ExactMatrixEncoder
import FormalRV.Compile.Code.FastEncodingCompleteness

/-!
# Completeness of signed-amplitude encoders

This module checks the completeness of signed-amplitude encoders against the actual stabilizer projector
(`projected`, `check`). An accepted `Certificate` fixes every stabilizer (`Certificate.stabilizer`,
`Certificate.projector_fixed`), relates the scaled projector to the encoder (`Certificate.scaled_projector`,
`Certificate.reconstruct`), and has exactly the codespace as its range (`Certificate.range_iff`).
-/

namespace FormalRV.Compile.ExactMatrixCompleteness

open FormalRV.QParamQEC.Syntax
open CodeInterpretation SignedPauliMatrix EncodingIsometry ExactCodeEncoder EncodingCompleteness
open scoped Matrix

/-- Generate candidate columns from the declared checks and computational-basis seeds.
The caller supplies only finite classical seeds and a proposed normalization. All resulting
amplitudes, normalization, code membership and completeness still require checked certificates. -/
def projected (code : CodeBlock) (normSquared : Nat)
    (seeds : Fin (2 ^ code.k) → Fin (2 ^ code.n)) :
    ExactMatrixEncoder.Witness (Fin (2 ^ code.n)) (Fin (2 ^ code.k)) where
  normSquared := normSquared
  amplitudes := fun i j ↦ FastEncodingCompleteness.values
    (FastEncodingCompleteness.projector code.n code.stabs (seeds j)) i

def check (code : CodeBlock)
    (w : ExactMatrixEncoder.Witness (Fin (2 ^ code.n)) (Fin (2 ^ code.k))) : Bool :=
  decide (∀ j i : Fin (2 ^ code.n),
    ((2 ^ code.stabs.length : Nat) • (w.amplitudes * w.amplitudes.conjTranspose)) i j =
      w.normSquared • FastEncodingCompleteness.values
        (FastEncodingCompleteness.projector code.n code.stabs j) i)

structure Certificate (code : CodeBlock) where
  encoder : ExactMatrixEncoder.Certificate (Fin (2 ^ code.n)) (Fin (2 ^ code.k))
  stabilizers : code.stabs.all (fun op ↦ decide
    (exactSigned code.n (denseOper code.n op) * encoder.witness.amplitudes =
      encoder.witness.amplitudes)) = true
  complete : check code encoder.witness = true

variable {code : CodeBlock}

theorem Certificate.stabilizer (c : Certificate code) (op : CodeOper) (hop : op ∈ code.stabs) :
    signedMatrix code.n (denseOper code.n op) * c.encoder.matrix = c.encoder.matrix := by
  have h := of_decide_eq_true (List.all_eq_true.mp c.stabilizers op hop)
  simpa only [exactSigned_correct] using! ExactMatrixEncoder.fixed c.encoder.witness _ h

theorem Certificate.scaled_projector (c : Certificate code) :
    (2 : ℂ) ^ code.stabs.length • (c.encoder.matrix * c.encoder.matrix.conjTranspose) =
      projectorSum code.n code.stabs := by
  have hv : 0 < c.encoder.witness.normSquared ∧ _ := of_decide_eq_true c.encoder.accepted
  haveI : Nonempty (Fin c.encoder.witness.normSquared) := ⟨⟨0, hv.1⟩⟩
  have he : (2 ^ code.stabs.length : Nat) •
      (c.encoder.witness.amplitudes * c.encoder.witness.amplitudes.conjTranspose) =
      c.encoder.witness.normSquared • exactProjectorSum code.n code.stabs := by
    have h := of_decide_eq_true c.complete
    funext i j
    simpa only [FastEncodingCompleteness.values_projector, Matrix.mulVec_single_one,
      Matrix.col_apply, Pi.smul_apply] using! h j i
  have hc := congrArg GaussianInt.toComplex.mapMatrix he
  have hp : (exactProjectorSum code.n code.stabs).map GaussianInt.toComplex =
      projectorSum code.n code.stabs := exactProjectorSum_correct code.n code.stabs
  simp only [map_nsmul, RingHom.mapMatrix_apply, Matrix.map_mul,
    ExecutionEncoding.map_adjoint, hp] at hc
  have hc' : ((2 ^ code.stabs.length : Nat) : ℂ) •
      (c.encoder.witness.amplitudes.map GaussianInt.toComplex *
        (c.encoder.witness.amplitudes.map GaussianInt.toComplex).conjTranspose) =
      (c.encoder.witness.normSquared : ℂ) • projectorSum code.n code.stabs := by
    simpa only [Nat.cast_smul_eq_nsmul] using! hc
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hc'
  let a := normalization (Fin c.encoder.witness.normSquared)
  calc
    _ = (a * star a) • ((2 : ℂ) ^ code.stabs.length •
        (c.encoder.witness.amplitudes.map GaussianInt.toComplex *
          (c.encoder.witness.amplitudes.map GaussianInt.toComplex).conjTranspose)) := by
      simp only [ExactMatrixEncoder.Witness.matrix, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      dsimp [a]
      ring
    _ = (a * star a) • ((c.encoder.witness.normSquared : ℂ) •
        projectorSum code.n code.stabs) := congrArg ((a * star a) • ·) hc'
    _ = _ := by
      rw [smul_smul, mul_comm a (star a)]
      have hn := normalization_norm (S := Fin c.encoder.witness.normSquared)
      simp only [Fintype.card_fin] at hn
      rw [hn, one_smul]

theorem Certificate.projector_fixed (c : Certificate code) (v : Fin (2 ^ code.n) → ℂ)
    (hv : Codespace code v) : (c.encoder.matrix * c.encoder.matrix.conjTranspose) *ᵥ v = v := by
  have h := congrArg (fun M ↦ M *ᵥ v) c.scaled_projector
  dsimp only at h
  rw [Matrix.smul_mulVec, projectorSum_fixed code.n code.stabs v hv] at h
  funext i
  apply mul_left_cancel₀ (pow_ne_zero code.stabs.length (by norm_num : (2 : ℂ) ≠ 0))
  exact congrFun h i

theorem Certificate.range_iff (c : Certificate code) (v : Fin (2 ^ code.n) → ℂ) :
    (∃ logical, c.encoder.matrix *ᵥ logical = v) ↔ Codespace code v := by
  constructor
  · rintro ⟨logical, rfl⟩ op hop
    rw [Matrix.mulVec_mulVec, c.stabilizer op hop]
  · intro hv
    exact ⟨c.encoder.matrix.conjTranspose *ᵥ v, by
      rw [Matrix.mulVec_mulVec]; exact c.projector_fixed v hv⟩

/-- Every bilaterally supported density/operator is recovered, including off-diagonal terms. -/
theorem Certificate.reconstruct (c : Certificate code)
    (ρ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ)
    (h : ∀ op ∈ code.stabs, signedMatrix code.n (denseOper code.n op) * ρ = ρ ∧
      ρ * (signedMatrix code.n (denseOper code.n op)).conjTranspose = ρ) :
    encodeDensity c.encoder.matrix (c.encoder.matrix.conjTranspose * ρ * c.encoder.matrix) = ρ := by
  have left : ∀ σ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ,
      (∀ op ∈ code.stabs, signedMatrix code.n (denseOper code.n op) * σ = σ) →
      (c.encoder.matrix * c.encoder.matrix.conjTranspose) * σ = σ := by
    intro σ hs
    funext i j
    exact congrFun (c.projector_fixed (σ.col j) (fun op hop ↦
      congrArg (fun M ↦ M.col j) (hs op hop))) i
  have hl := left ρ (fun op hop ↦ (h op hop).1)
  have hr : ρ * (c.encoder.matrix * c.encoder.matrix.conjTranspose) = ρ := by
    have hs := left ρ.conjTranspose (fun op hop ↦ by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using!
        congrArg Matrix.conjTranspose (h op hop).2)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using!
      congrArg Matrix.conjTranspose hs
  calc
    _ = (c.encoder.matrix * c.encoder.matrix.conjTranspose) * ρ *
        (c.encoder.matrix * c.encoder.matrix.conjTranspose) := by
      simp only [encodeDensity, Matrix.mul_assoc]
    _ = ρ := by rw [hl, hr]

#verify_clean Certificate.stabilizer
#verify_clean Certificate.scaled_projector
#verify_clean Certificate.projector_fixed
#verify_clean Certificate.range_iff
#verify_clean Certificate.reconstruct

end FormalRV.Compile.ExactMatrixCompleteness
