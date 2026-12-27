import FormalRV.Compile.System.Protocol.SystemControlled

/-!
# Composition of local encoder conjugation certificates

This module composes local encoder conjugation certificates using the established chronological matrix
product. A local conjugation equation lifts through an arbitrary spectator operator (`spectator`), so
lifting does not require a separable input state, and through any bijective address embedding
(`reindex`, `reindex_isometry`). `word` composes the local update laws of a finite word, `word_isometry`
keeps isometry for the same product, and `eigenstate` transports an actual eigenstate with its
eigenvalue. Gate recognition, address embeddings and the initial stabilizers remain explicit
obligations; these theorems do not assert that an arbitrary compiler output meets them.
-/

namespace FormalRV.Compile.EncoderConjugation

open Matrix SystemControlled
open scoped Kronecker

variable {d s e : Type*} [Fintype d] [DecidableEq d]

/-- A local conjugation equation lifts through an arbitrary spectator operator. -/
theorem spectator [Fintype s] [DecidableEq s] (U P Q : Matrix d d ℂ)
    (R : Matrix s s ℂ) (h : U * P * Uᴴ = Q) :
    (R ⊗ₖ P) |> fun A ↦ (1 ⊗ₖ U) * A * (1 ⊗ₖ U)ᴴ = R ⊗ₖ Q := by
  dsimp only
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, h]

/-- Any bijective physical address embedding preserves the complete conjugation equation. -/
theorem reindex [Fintype e] (f : d ≃ e) (U P Q : Matrix d d ℂ)
    (h : U * P * Uᴴ = Q) :
    Matrix.reindex f f U * Matrix.reindex f f P * (Matrix.reindex f f U)ᴴ =
      Matrix.reindex f f Q := by
  rw [Matrix.conjTranspose_reindex]
  change U.submatrix f.symm f.symm * P.submatrix f.symm f.symm *
    Uᴴ.submatrix f.symm f.symm = Q.submatrix f.symm f.symm
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

theorem product_cons (U : Matrix d d ℂ) (us : List (Matrix d d ℂ)) :
    chronologicalProduct (U :: us) = chronologicalProduct us * U := by
  simpa [chronologicalProduct] using! chronologicalProduct_append [U] us

/-- A finite word needs only its local update laws; callers do not reprove its matrix product. -/
theorem word {G L : Type*} (matrix : G → Matrix d d ℂ) (observable : L → Matrix d d ℂ)
    (update : L → G → L)
    (localLaw : ∀ g p, matrix g * observable p * (matrix g)ᴴ = observable (update p g))
    (gs : List G) (p : L) :
    chronologicalProduct (gs.map matrix) * observable p *
        (chronologicalProduct (gs.map matrix))ᴴ = observable (gs.foldl update p) := by
  induction gs generalizing p with
  | nil => simp [chronologicalProduct]
  | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, product_cons, Matrix.conjTranspose_mul]
      calc
        _ = chronologicalProduct (gs.map matrix) *
            (matrix g * observable p * (matrix g)ᴴ) *
            (chronologicalProduct (gs.map matrix))ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [localLaw]; exact ih (update p g)

/-- Isometry is retained for the same chronological product used in the conjugation proof. -/
theorem word_isometry (us : List (Matrix d d ℂ))
    (h : ∀ U ∈ us, Uᴴ * U = 1) :
    (chronologicalProduct us)ᴴ * chronologicalProduct us = 1 := by
  induction us with
  | nil => simp [chronologicalProduct]
  | cons U us ih =>
      rw [product_cons, Matrix.conjTranspose_mul]
      calc
        _ = Uᴴ * ((chronologicalProduct us)ᴴ * chronologicalProduct us) * U := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih (fun V hv ↦ h V (by simp [hv]))]; simpa using! h U (by simp)

/-- Conjugation and isometry transport an actual eigenstate, retaining its eigenvalue. -/
theorem eigenstate (U P Q : Matrix d d ℂ) (v : d → ℂ) (a : ℂ)
    (hu : Uᴴ * U = 1) (hc : U * P * Uᴴ = Q) (hv : P *ᵥ v = a • v) :
    Q *ᵥ (U *ᵥ v) = a • (U *ᵥ v) := by
  rw [← hc, Matrix.mulVec_mulVec]
  have h : U * P * Uᴴ * U = U * P := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [h, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

theorem reindex_isometry [Fintype e] [DecidableEq e] (f : d ≃ e)
    (U : Matrix d d ℂ) (h : Uᴴ * U = 1) :
    (Matrix.reindex f f U)ᴴ * Matrix.reindex f f U = 1 := by
  rw [Matrix.conjTranspose_reindex]
  change Uᴴ.submatrix f.symm f.symm * U.submatrix f.symm f.symm = 1
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

#verify_clean spectator
#verify_clean reindex
#verify_clean product_cons
#verify_clean word
#verify_clean word_isometry
#verify_clean eigenstate
#verify_clean reindex_isometry

end FormalRV.Compile.EncoderConjugation
