import FormalRV.Compile.Register.SpectatorReset
import FormalRV.Compile.Preparation.PreparationTrace

/-! Compositional reset rules for independently prepared blocks. The input may be entangled
with either block and any retained spectator; no clean-input or separability premise is used.
These rules connect a sequence of allocation/reset instructions to one source preparation. -/
namespace FormalRV.Compile.ResetComposition

open Matrix PreparationExecution EncodedBlockReset
open scoped BigOperators Kronecker

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
  [DecidableEq S] [DecidableEq A] [DecidableEq B]

def first : ((S × A) × B) ≃ ((S × B) × A) where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def pair (α : A → ℂ) (β : B → ℂ) : A × B → ℂ :=
  fun ab ↦ α ab.1 * β ab.2

theorem fuse (α : A → ℂ) (β : B → ℂ)
    (ρ : Matrix ((S × A) × B) ((S × A) × B) ℂ) :
    deliver β (resetAlong first α ρ) =
      resetAlong (Equiv.prodAssoc S A B) (pair α β) ρ := by
  ext ⟨⟨s, a⟩, b⟩ ⟨⟨t, c⟩, d⟩
  simp only [resetAlong, deliver_eq_replace, replace, partialTrace,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pureDensity, pair,
    first, Equiv.coe_fn_mk, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type, StarMul.star_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Equiv.symm, Equiv.coe_fn_mk]
  ring

/-- The same local fusion rule works in an arbitrary surrounding physical register chart. -/
theorem fuse_at {P : Type*} [Fintype P] [DecidableEq P]
    (layout : P ≃ ((S × A) × B)) (α : A → ℂ) (β : B → ℂ)
    (ρ : Matrix P P ℂ) :
    resetAlong layout β (resetAlong (layout.trans first) α ρ) =
      resetAlong (layout.trans (Equiv.prodAssoc S A B)) (pair α β) ρ := by
  have h := congrArg (fun M ↦ M.submatrix layout layout)
    (fuse α β (ρ.submatrix layout.symm layout.symm))
  simpa only [resetAlong, Matrix.submatrix_submatrix, Function.comp_def,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    Equiv.trans_apply, Equiv.symm_trans_apply] using h

/-- Preparing both sides of a bipartite register erases exactly its previous information.
The original trace is retained, so this is a channel identity on unnormalized inputs too. -/
theorem both (α : A → ℂ) (β : B → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) :
    deliver β (resetAlong (Equiv.prodComm A B) α ρ) =
      Matrix.trace ρ • (pureDensity α ⊗ₖ pureDensity β) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [resetAlong, deliver_eq_replace, replace, partialTrace,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodComm_apply,
    Equiv.prodComm_symm, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Prod.swap]
  ring

theorem both_at {P : Type*} [Fintype P] [DecidableEq P]
    (layout : P ≃ A × B) (α : A → ℂ) (β : B → ℂ) (ρ : Matrix P P ℂ) :
    resetAlong layout β (resetAlong (layout.trans (Equiv.prodComm A B)) α ρ) =
      Matrix.trace ρ • (pureDensity α ⊗ₖ pureDensity β).submatrix layout layout := by
  have h := congrArg (fun M ↦ M.submatrix layout layout)
    (both α β (ρ.submatrix layout.symm layout.symm))
  simpa only [resetAlong, Matrix.submatrix_submatrix, Function.comp_def,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    PreparationTrace.trace_submatrix_equiv, Matrix.submatrix_smul, Pi.smul_apply] using h

#verify_clean fuse
#verify_clean fuse_at
#verify_clean both
#verify_clean both_at

end FormalRV.Compile.ResetComposition
