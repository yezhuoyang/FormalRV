import FormalRV.Compile.Register.Encoded.EncodedActiveReset

/-!
# Encoded resource reset for codes with several logical qubits

This module proves resource reset for codes with any number of logical qubits. The whole block is
decoded (`decode`, `decode_encoded`) and the unused logical slots are traced out (`forget`,
`discard_forget`, `forget_trace`, `forget_reset`); those old slots are not projected onto zero. A
fresh resource (`prepared`) initializes the unused slots explicitly, while its active ports may be
entangled (as for CCZ). `fresh_correct`, `checked_fresh_correct` and `decode_trace` state the reset
law for an isometric encoder and for a checked `BlockEncoding.Certificate`.
-/

namespace FormalRV.Compile.EncodedResourceReset

open PreparationExecution PreparationObservation EncodedActiveReset
open scoped Matrix BigOperators

variable {P S H L : Type*} [Fintype P] [Fintype S] [Fintype H] [Fintype L]
  [DecidableEq P] [DecidableEq S] [DecidableEq H] [DecidableEq L]

def prepared (hidden : H) (ψ : L → ℂ) : H × L → ℂ :=
  fun i ↦ if i.1 = hidden then ψ i.2 else 0

noncomputable def forget (ρ : Matrix (S × (H × L)) (S × (H × L)) ℂ) :
    Matrix (S × L) (S × L) ℂ := fun i j ↦ ∑ h, ρ (i.1, (h, i.2)) (j.1, (h, j.2))

omit [Fintype S] [DecidableEq S] [DecidableEq H] [DecidableEq L] in
theorem discard_forget (ρ : Matrix (S × (H × L)) (S × (H × L)) ℂ) :
    partialTrace (forget ρ) = partialTrace ρ := by
  ext i j
  simp only [partialTrace, forget, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq S] [DecidableEq H] [DecidableEq L] in
theorem forget_trace (ρ : Matrix (S × (H × L)) (S × (H × L)) ℂ) :
    Matrix.trace (forget ρ) = Matrix.trace ρ := by
  simp only [Matrix.trace, Matrix.diag, forget, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem forget_reset (hidden : H) (ψ : L → ℂ)
    (ρ : Matrix (S × (H × L)) (S × (H × L)) ℂ) :
    forget (deliver (prepared hidden ψ) ρ) = deliver ψ (forget ρ) := by
  simp only [deliver_eq_replace, replace, discard_forget]
  ext i j
  simp [forget, pureDensity, prepared, Matrix.kroneckerMap_apply]

noncomputable def decode (E : Matrix P (H × L) ℂ) (ρ : Matrix (S × P) (S × P) ℂ) :
    Matrix (S × L) (S × L) ℂ := forget (decodePort E ρ)

omit [DecidableEq P] in
theorem decode_encoded (E : Matrix P (H × L) ℂ) (hE : E.conjTranspose * E = 1)
    (ρ : Matrix (S × (H × L)) (S × (H × L)) ℂ) :
    decode E (encodePort E ρ) = forget ρ := by
  rw [decode, decode_encode E hE]

/-- Arbitrary old hidden logical slots are discarded, including all their correlations. -/
theorem fresh_correct (E : Matrix P (H × L) ℂ) (hE : E.conjTranspose * E = 1)
    (hidden : H) (ψ : L → ℂ) (ρ : Matrix ((S × P) × P) ((S × P) × P) ℂ)
    (hs : encodePort E (decodePort E (observeOld ρ)) = observeOld ρ) :
    decode E (observeFresh (deliver (E *ᵥ prepared hidden ψ) ρ)) =
      deliver ψ (decode E (observeOld ρ)) := by
  unfold decode
  rw [EncodedActiveReset.fresh_correct E hE _ ρ hs, forget_reset]

theorem checked_fresh_correct (c : BlockEncoding.Certificate P (H × L)) (hidden : H)
    (ψ : L → ℂ) (ρ : Matrix ((S × P) × P) ((S × P) × P) ℂ)
    (h : ∀ A ∈ (BlockEncoding.pair (BlockEncoding.identity S) c).checks,
      A * observeOld ρ = observeOld ρ ∧ observeOld ρ * A.conjTranspose = observeOld ρ) :
    decode c.matrix (observeFresh (deliver (c.matrix *ᵥ prepared hidden ψ) ρ)) =
      deliver ψ (decode c.matrix (observeOld ρ)) :=
  fresh_correct c.matrix c.isometry hidden ψ ρ (active_reconstruction c _ h)

theorem decode_trace (c : BlockEncoding.Certificate P (H × L))
    (ρ : Matrix (S × P) (S × P) ℂ)
    (h : ∀ A ∈ (BlockEncoding.pair (BlockEncoding.identity S) c).checks,
      A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    Matrix.trace (decode c.matrix ρ) = Matrix.trace ρ := by
  rw [decode, forget_trace]
  exact EncodedActiveReset.decode_trace c.matrix c.isometry ρ (active_reconstruction c _ h)

#verify_clean discard_forget
#verify_clean forget_trace
#verify_clean forget_reset
#verify_clean decode_encoded
#verify_clean fresh_correct
#verify_clean checked_fresh_correct
#verify_clean decode_trace

end FormalRV.Compile.EncodedResourceReset
