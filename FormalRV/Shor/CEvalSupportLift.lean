import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Verifier

/-!
# Superoperator-linearity lift of channel agreement from basis pairs to pure states

This module proves that two density channels agreeing on every basis-pair outer product `|F i⟩⟨F j|`
of a finite support agree on every pure density `|ψ⟩⟨ψ|` with `ψ = ∑ᵢ αᵢ • |F i⟩`
(`c_eval_eq_of_agree_on_support`). The proof is superoperator linearity alone: `c_eval` is additive
and homogeneous, so it distributes over the double-sum expansion of the outer product
(`outer_sum_expand`). No positivity or density structure is used, so the statement holds for
arbitrary `BaseCom` channels and complex coefficients. It is the lift that turns per-basis-pair
stage equalities into equalities on a whole QPE-prefix density; the per-pair agreement is a
hypothesis here.
-/

namespace FormalRV.Shor.CEvalSupportLift

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

/-- **Outer product of a finite sum expands to a double sum of pair outer products.**
    Pure linear algebra: `(∑ᵢ αᵢ vᵢ)(∑ⱼ αⱼ vⱼ)ᴴ = ∑ᵢ ∑ⱼ (αᵢ · star αⱼ) • (vᵢ vⱼᴴ)`. -/
theorem outer_sum_expand {dim : Nat} {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (v : ι → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (∑ i ∈ s, α i • v i) * (∑ j ∈ s, α j • v j)ᴴ
      = ∑ i ∈ s, ∑ j ∈ s, (α i * star (α j)) • (v i * (v j)ᴴ) := by
  rw [Matrix.conjTranspose_sum]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- **The superoperator-linearity lift.**  If `c_eval C₁` and `c_eval C₂` agree on every
    basis-pair outer product `|F i⟩⟨F j|` (`i, j ∈ s`), then they agree on the pure density
    `|ψ⟩⟨ψ|` for `ψ = ∑ᵢ αᵢ • |F i⟩`.

    Pure superoperator linearity — additivity (`c_eval_add` ⇒ `c_eval_finset_sum`) plus
    homogeneity (`c_eval_smul`) — pushes both channels through the double-sum expansion of the
    outer product, where the per-pair hypothesis `hagree` closes each summand.  No positivity or
    density structure is required. -/
theorem c_eval_eq_of_agree_on_support {dim : Nat} {ι : Type*}
    (C₁ C₂ : BaseCom dim) (s : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool))
    (hagree : ∀ i ∈ s, ∀ j ∈ s,
        c_eval C₁ (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ)
          = c_eval C₂ (f_to_vec dim (F i) * (f_to_vec dim (F j))ᴴ)) :
    c_eval C₁ ((∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ)
      = c_eval C₂ ((∑ i ∈ s, α i • f_to_vec dim (F i)) * (∑ j ∈ s, α j • f_to_vec dim (F j))ᴴ) := by
  -- Expand the pure density `|ψ⟩⟨ψ|` into a double sum of pair outer products.
  rw [outer_sum_expand s α (fun i => f_to_vec dim (F i))]
  -- Push each channel through the (nested) finite sum and the scalars.
  rw [c_eval_finset_sum]
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [c_eval_finset_sum, c_eval_finset_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [c_eval_smul, c_eval_smul, hagree i hi j hj]

#verify_clean outer_sum_expand
#verify_clean c_eval_eq_of_agree_on_support

end FormalRV.Shor.CEvalSupportLift
