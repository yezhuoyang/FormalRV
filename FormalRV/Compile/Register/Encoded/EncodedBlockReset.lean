import FormalRV.Compile.Register.Encoded.EncodedActiveReset

/-!
# Encoded resource reset commutes with the encoder of the other blocks

This module proves that resetting an encoded resource commutes with the complete encoder of the other
blocks. The input is an arbitrary joint matrix, so spectator/resource entanglement is retained up to
precisely the correlations discarded by the source reset. The main results are `reset_left`,
`reset_pair` (through `encode_pair`) and the checked form `checked_reset`; the `Reindex` section
transports them along physical and logical reindexings (`encode_reindex`, `resetAlong`,
`reset_transport`).
-/

namespace FormalRV.Compile.EncodedBlockReset

open PreparationExecution PreparationObservation EncodingIsometry
open scoped Matrix BigOperators Kronecker

variable {P S Q L : Type*} [Fintype P] [Fintype S] [Fintype Q] [Fintype L]
  [DecidableEq P] [DecidableEq S] [DecidableEq Q] [DecidableEq L]

omit [DecidableEq P] in
theorem decode_encode (E : Matrix P L ℂ) (hE : E.conjTranspose * E = 1)
    (ρ : Matrix L L ℂ) : E.conjTranspose * encodeDensity E ρ * E = ρ := by
  simp only [encodeDensity, Matrix.mul_assoc, ← Matrix.mul_assoc E.conjTranspose E,
    hE, Matrix.one_mul, Matrix.mul_one]

omit [Fintype P] [DecidableEq P] [DecidableEq S] in
theorem trace_resource_left (E : Matrix P S ℂ) (ρ : Matrix (S × L) (S × L) ℂ) :
    partialTrace (encodeDensity (E ⊗ₖ (1 : Matrix L L ℂ)) ρ) =
      encodeDensity E (partialTrace ρ) := by
  ext i j
  simp only [partialTrace, encodeDensity, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    apply_ite, star_zero, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem reset_left (E : Matrix P S ℂ) (ψ : L → ℂ)
    (ρ : Matrix (S × L) (S × L) ℂ) :
    deliver ψ (encodeDensity (E ⊗ₖ (1 : Matrix L L ℂ)) ρ) =
      encodeDensity (E ⊗ₖ (1 : Matrix L L ℂ)) (deliver ψ ρ) := by
  rw [deliver_eq_replace, deliver_eq_replace]
  simp only [replace]
  rw [trace_resource_left]
  simp only [encodeDensity, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

omit [Fintype Q] [DecidableEq S] [DecidableEq Q] in
theorem encode_pair (E : Matrix P S ℂ) (F : Matrix Q L ℂ)
    (ρ : Matrix (S × L) (S × L) ℂ) :
    encodeDensity (E ⊗ₖ F) ρ =
      encodePort F (encodeDensity (E ⊗ₖ (1 : Matrix L L ℂ)) ρ) := by
  simp only [encodeDensity, encodePort, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  calc
    _ = (((1 : Matrix P P ℂ) ⊗ₖ F) * (E ⊗ₖ (1 : Matrix L L ℂ))) * ρ *
        ((E.conjTranspose ⊗ₖ (1 : Matrix L L ℂ)) *
          ((1 : Matrix P P ℂ) ⊗ₖ F.conjTranspose)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp
    _ = _ := by simp only [Matrix.mul_assoc]

theorem reset_pair (E : Matrix P S ℂ) (F : Matrix Q L ℂ)
    (hF : F.conjTranspose * F = 1) (ψ : L → ℂ)
    (ρ : Matrix (S × L) (S × L) ℂ) :
    deliver (F *ᵥ ψ) (encodeDensity (E ⊗ₖ F) ρ) =
      encodeDensity (E ⊗ₖ F) (deliver ψ ρ) := by
  rw [encode_pair E F ρ, encode_pair E F (deliver ψ ρ)]
  rw [deliver_eq_replace, ← reset_encoding F hF, ← deliver_eq_replace, reset_left]

theorem checked_reset (rest : BlockEncoding.Certificate P S)
    (resource : BlockEncoding.Certificate Q L) (ψ : L → ℂ)
    (ρ : Matrix (S × L) (S × L) ℂ) :
    deliver (resource.matrix *ᵥ ψ)
        (encodeDensity (BlockEncoding.pair rest resource).matrix ρ) =
      encodeDensity (BlockEncoding.pair rest resource).matrix (deliver ψ ρ) :=
  reset_pair rest.matrix resource.matrix resource.isometry ψ ρ

section Reindex

variable {P' L' : Type*} [Fintype P'] [Fintype L'] [DecidableEq P'] [DecidableEq L']

omit [Fintype P] [DecidableEq P] [DecidableEq L]
    [Fintype P'] [DecidableEq P'] [DecidableEq L'] in
theorem encode_reindex (E : Matrix P L ℂ) (physical : P' ≃ P) (logical : L' ≃ L)
    (ρ : Matrix L' L' ℂ) :
    encodeDensity (E.submatrix physical logical) ρ =
      (encodeDensity E (ρ.submatrix logical.symm logical.symm)).submatrix physical physical := by
  have he : ρ = (ρ.submatrix logical.symm logical.symm).submatrix logical logical := by
    simp
  conv_lhs => rw [he]
  simp only [encodeDensity, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

noncomputable def resetAlong (partition : P' ≃ P × Q) (ψ : Q → ℂ) (ρ : Matrix P' P' ℂ) :=
  (deliver ψ (ρ.submatrix partition.symm partition.symm)).submatrix partition partition

omit [Fintype P'] [DecidableEq P'] [DecidableEq L'] in
theorem reset_transport (E : Matrix P S ℂ) (F : Matrix Q L ℂ)
    (hF : F.conjTranspose * F = 1) (ψ : L → ℂ)
    (physical : P' ≃ P × Q) (logical : L' ≃ S × L) (ρ : Matrix L' L' ℂ) :
    resetAlong physical (F *ᵥ ψ) (encodeDensity ((E ⊗ₖ F).submatrix physical logical) ρ) =
      encodeDensity ((E ⊗ₖ F).submatrix physical logical) (resetAlong logical ψ ρ) := by
  simp only [resetAlong, encode_reindex, Matrix.submatrix_submatrix, Function.comp_def,
    Equiv.apply_symm_apply]
  exact congrArg (fun M ↦ M.submatrix physical physical)
    (reset_pair E F hF ψ (ρ.submatrix logical.symm logical.symm))

end Reindex

#verify_clean decode_encode
#verify_clean trace_resource_left
#verify_clean reset_left
#verify_clean encode_pair
#verify_clean reset_pair
#verify_clean checked_reset
#verify_clean encode_reindex
#verify_clean reset_transport

end FormalRV.Compile.EncodedBlockReset
