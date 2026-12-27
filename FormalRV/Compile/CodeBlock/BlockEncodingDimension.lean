import FormalRV.Compile.CodeBlock.BlockEncodingFamily

/-!
# Dimension of the codespace of a block certificate

This module shows that the full common eigenspace of a compositional block certificate has exactly its
declared logical Hilbert-space dimension: `Certificate.logical_dimension` gives
`finrank (codespace c.checks) = card L`, through the linear equivalence `Certificate.linearEquiv`, and
`repeated_logical_dimension` gives the same for uniform block families. No product-state restriction or
extra range assumption is used.
-/

namespace FormalRV.Compile.BlockEncoding

open scoped Matrix

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

def codespace (checks : List (Matrix P P ℂ)) : Submodule ℂ (P → ℂ) where
  carrier := {v | ∀ S ∈ checks, S *ᵥ v = v}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw S hS
    simp only [Matrix.mulVec_add, hv S hS, hw S hS]
  smul_mem' := by
    intro a v hv S hS
    simp only [Matrix.mulVec_smul, hv S hS]

noncomputable def Certificate.linearMap (c : Certificate P L) :
    (L → ℂ) →ₗ[ℂ] codespace c.checks where
  toFun v := ⟨c.matrix *ᵥ v, by
    intro S hS
    rw [Matrix.mulVec_mulVec, c.fixed S hS]⟩
  map_add' v w := Subtype.ext (Matrix.mulVec_add _ _ _)
  map_smul' a v := Subtype.ext (Matrix.mulVec_smul _ _ _)

noncomputable def Certificate.linearEquiv (c : Certificate P L) :
    (L → ℂ) ≃ₗ[ℂ] codespace c.checks :=
  LinearEquiv.ofBijective c.linearMap ⟨by
    intro v w h
    have hh := congrArg (fun u : codespace c.checks ↦ c.matrix.conjTranspose *ᵥ u.val) h
    simpa only [Certificate.linearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVec_mulVec, c.isometry, Matrix.one_mulVec] using! hh,
    by
      intro v
      obtain ⟨logical, h⟩ := (c.range_iff v.val).mpr v.property
      exact ⟨logical, Subtype.ext h⟩⟩

theorem Certificate.logical_dimension (c : Certificate P L) :
    Module.finrank ℂ (codespace c.checks) = Fintype.card L := by
  rw [← c.linearEquiv.finrank_eq]
  simp

theorem card_space (P : Type) [Fintype P] (count : Nat) :
    Fintype.card (Space P count) = Fintype.card P ^ count := by
  induction count with
  | zero => rw [pow_zero]; exact Fintype.card_punit
  | succ count ih =>
      change Fintype.card (P × Space P count) = _
      rw [Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

/-- Uniformly repeated code blocks have the full advertised number of logical qubits. -/
theorem repeated_logical_dimension {n k : Nat}
    (c : Certificate (Fin (2 ^ n)) (Fin (2 ^ k))) (count : Nat) :
    Module.finrank ℂ (codespace (repeated c count).checks) = 2 ^ (k * count) := by
  rw [(repeated c count).logical_dimension, card_space, Fintype.card_fin, pow_mul]

#verify_clean Certificate.linearEquiv
#verify_clean Certificate.logical_dimension
#verify_clean card_space
#verify_clean repeated_logical_dimension

end FormalRV.Compile.BlockEncoding
