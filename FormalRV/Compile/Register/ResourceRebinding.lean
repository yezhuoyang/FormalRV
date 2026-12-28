import FormalRV.Compile.Register.Encoded.EncodedResourceReset
import FormalRV.Compile.Register.Encoded.EncodedBlockReset

/-!
# Rebinding fresh resource blocks

Fresh resource blocks may contain additional logical slots. Rebinding keeps the requested joint
resource, traces the old source ports and the fresh unused slots, and implements exactly the source
reset (`before`, `after`, `reset`, `trace`); `decode`, `encoded_reset`, `supported_reset`,
`discard_reset` and `observed_reset` give the encoded and observed forms. Old ports need not be
grouped into code blocks or be initially unentangled.
-/

namespace FormalRV.Compile.ResourceRebinding

open PreparationExecution EncodedResourceReset
open scoped Matrix BigOperators

variable {S L H : Type*} [Fintype S] [Fintype L] [Fintype H]
  [DecidableEq S] [DecidableEq L] [DecidableEq H]

noncomputable def before (ρ : Matrix ((S × L) × (H × L)) ((S × L) × (H × L)) ℂ) :=
  partialTrace ρ

noncomputable def after (ρ : Matrix ((S × L) × (H × L)) ((S × L) × (H × L)) ℂ) :
    Matrix (S × L) (S × L) ℂ :=
  fun i j ↦ ∑ old, ∑ hidden, ρ ((i.1, old), (hidden, i.2)) ((j.1, old), (hidden, j.2))

theorem reset (hidden : H) (ψ : L → ℂ)
    (ρ : Matrix ((S × L) × (H × L)) ((S × L) × (H × L)) ℂ) :
    after (deliver (prepared hidden ψ) ρ) = deliver ψ (before ρ) := by
  simp only [deliver_eq_replace, replace]
  ext i j
  simp [after, before, prepared, pureDensity, partialTrace, Matrix.kroneckerMap_apply,
    Finset.sum_mul]

omit [DecidableEq S] [DecidableEq L] [DecidableEq H] in
theorem trace (ρ : Matrix ((S × L) × (H × L)) ((S × L) × (H × L)) ℂ) :
    Matrix.trace (after ρ) = Matrix.trace (before ρ) := by
  simp only [Matrix.trace, Matrix.diag, after, before, partialTrace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro spectator _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro old _
  exact Finset.sum_comm

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

noncomputable def decode (rest : BlockEncoding.Certificate P (S × L))
    (resource : BlockEncoding.Certificate Q (H × L)) (ρ : Matrix (P × Q) (P × Q) ℂ) :=
  (BlockEncoding.pair rest resource).matrix.conjTranspose * ρ *
    (BlockEncoding.pair rest resource).matrix

theorem encoded_reset (rest : BlockEncoding.Certificate P (S × L))
    (resource : BlockEncoding.Certificate Q (H × L)) (hidden : H) (ψ : L → ℂ)
    (ρ : Matrix ((S × L) × (H × L)) ((S × L) × (H × L)) ℂ) :
    after (decode rest resource (deliver (resource.matrix *ᵥ prepared hidden ψ)
        (EncodingIsometry.encodeDensity (BlockEncoding.pair rest resource).matrix ρ))) =
      deliver ψ (before ρ) := by
  rw [EncodedBlockReset.checked_reset]
  unfold decode
  rw [EncodedBlockReset.decode_encode _ (BlockEncoding.pair rest resource).isometry, reset]

theorem supported_reset (rest : BlockEncoding.Certificate P (S × L))
    (resource : BlockEncoding.Certificate Q (H × L)) (hidden : H) (ψ : L → ℂ)
    (ρ : Matrix (P × Q) (P × Q) ℂ)
    (h : ∀ A ∈ (BlockEncoding.pair rest resource).checks,
      A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    after (decode rest resource (deliver (resource.matrix *ᵥ prepared hidden ψ) ρ)) =
      deliver ψ (before (decode rest resource ρ)) := by
  have he := encoded_reset rest resource hidden ψ (decode rest resource ρ)
  have hr := EncodedActiveReset.reconstruct (BlockEncoding.pair rest resource) ρ h
  change EncodingIsometry.encodeDensity (BlockEncoding.pair rest resource).matrix
    (decode rest resource ρ) = ρ at hr
  rw [hr] at he
  exact he

section DiscardSpectators

variable {T : Type*} [Fintype T] [DecidableEq T]

noncomputable def discard (ρ : Matrix ((T × S) × L) ((T × S) × L) ℂ) :
    Matrix (S × L) (S × L) ℂ :=
  fun i j ↦ ∑ t, ρ ((t, i.1), i.2) ((t, j.1), j.2)

theorem discard_reset (ψ : L → ℂ) (ρ : Matrix ((T × S) × L) ((T × S) × L) ℂ) :
    discard (deliver ψ ρ) = deliver ψ (discard ρ) := by
  ext i j
  simp only [deliver_eq_replace, replace, discard, partialTrace, Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

theorem observed_reset (hidden : H) (ψ : L → ℂ)
    (ρ : Matrix (((T × S) × L) × (H × L)) (((T × S) × L) × (H × L)) ℂ) :
    discard (after (deliver (prepared hidden ψ) ρ)) =
      deliver ψ (discard (before ρ)) := by
  rw [reset, discard_reset]

end DiscardSpectators

#verify_clean discard_reset
#verify_clean observed_reset
#verify_clean reset
#verify_clean trace
#verify_clean encoded_reset
#verify_clean supported_reset

end FormalRV.Compile.ResourceRebinding
