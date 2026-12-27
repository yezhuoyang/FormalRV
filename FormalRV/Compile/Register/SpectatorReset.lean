import FormalRV.Compile.Register.Encoded.EncodedBlockReset

/-!
# Reset commuting with a spectator operator

Reset commutes with adjoining an arbitrary spectator operator (`partition`, `tensor`, `transport`, `reindex`).
This includes the zero source shadows used to represent unbound source ports, without a separability
assumption on the original storage register.
-/

namespace FormalRV.Compile.SpectatorReset

open PreparationExecution EncodedBlockReset
open scoped Matrix BigOperators Kronecker

variable {P S R H : Type*} [Fintype P] [Fintype S] [Fintype R] [Fintype H]
  [DecidableEq P] [DecidableEq S] [DecidableEq R] [DecidableEq H]

def partition (e : P ≃ S × R) : (P × H) ≃ ((S × H) × R) :=
  (Equiv.prodCongr e (Equiv.refl H)).trans
    { toFun := fun x ↦ ((x.1.1, x.2), x.1.2)
      invFun := fun x ↦ ((x.1.1, x.2), x.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

omit [Fintype P] [DecidableEq P] in
theorem tensor (e : P ≃ S × R) (ψ : R → ℂ) (ρ : Matrix P P ℂ) (σ : Matrix H H ℂ) :
    resetAlong (partition e) ψ (ρ ⊗ₖ σ) = resetAlong e ψ ρ ⊗ₖ σ := by
  ext i j
  simp only [resetAlong, deliver_eq_replace, replace, partialTrace,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  change (∑ r, ρ (e.symm ((e i.1).1, r)) (e.symm ((e j.1).1, r)) * σ i.2 j.2) *
      pureDensity ψ (e i.1).2 (e j.1).2 =
    (∑ r, ρ (e.symm ((e i.1).1, r)) (e.symm ((e j.1).1, r))) *
      pureDensity ψ (e i.1).2 (e j.1).2 * σ i.2 j.2
  rw [← Finset.sum_mul]
  ring

omit [Fintype P] [DecidableEq P] in
theorem transport {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : P ≃ S × R) (layout : Q ≃ P × H) (ψ : R → ℂ)
    (ρ : Matrix P P ℂ) (σ : Matrix H H ℂ) :
    resetAlong (layout.trans (partition e)) ψ ((ρ ⊗ₖ σ).submatrix layout layout) =
      (resetAlong e ψ ρ ⊗ₖ σ).submatrix layout layout := by
  have he : resetAlong (layout.trans (partition e)) ψ
      ((ρ ⊗ₖ σ).submatrix layout layout) =
        (resetAlong (partition e) ψ (ρ ⊗ₖ σ)).submatrix layout layout := by
    simp [resetAlong, Matrix.submatrix_submatrix, Function.comp_def]
  rw [he, tensor]

omit [Fintype P] [DecidableEq P] in
theorem reindex {Q : Type*} [Fintype Q] [DecidableEq Q]
    (e : P ≃ S × R) (left : H ≃ S) (right : Q ≃ R) (ψ : Q → ℂ) (ρ : Matrix P P ℂ) :
    resetAlong (e.trans (Equiv.prodCongr left.symm right.symm)) ψ ρ =
      resetAlong e (fun r ↦ ψ (right.symm r)) ρ := by
  ext i j
  simp only [resetAlong, deliver_eq_replace, replace, partialTrace, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, Equiv.symm_symm, Equiv.apply_symm_apply]
  change (∑ r, ρ (e.symm ((e i).1, right r)) (e.symm ((e j).1, right r))) *
      pureDensity ψ (right.symm (e i).2) (right.symm (e j).2) =
    (∑ r, ρ (e.symm ((e i).1, r)) (e.symm ((e j).1, r))) *
      pureDensity ψ (right.symm (e i).2) (right.symm (e j).2)
  congr 1
  exact Fintype.sum_equiv right _ _ (fun _ ↦ rfl)

#verify_clean reindex
#verify_clean tensor
#verify_clean transport

end FormalRV.Compile.SpectatorReset
