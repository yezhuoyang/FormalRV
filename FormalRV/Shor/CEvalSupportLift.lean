/-
  FormalRV.Shor.CEvalSupportLift — the generic SUPEROPERATOR-LINEARITY LIFT.
  ════════════════════════════════════════════════════════════════════════════════════════════

  A reusable "helper-C" mechanism: if two density channels `c_eval C₁`, `c_eval C₂` AGREE on
  every basis-pair outer product `|F i⟩⟨F j|` drawn from a finite support `s`, then they agree
  on ANY pure density `|ψ⟩⟨ψ|` whose vector `ψ = ∑ᵢ αᵢ • |F i⟩` is a finite complex combination
  of those basis states.

  This is pure superoperator linearity: `c_eval` is additive (`c_eval_add`) and homogeneous
  (`c_eval_smul`), so it distributes over the double-sum outer-product expansion of `|ψ⟩⟨ψ|`.
  NO positivity / density-matrix structure is used — the statement holds for arbitrary
  `BaseCom` channels and arbitrary complex coefficients `αᵢ`.

  Intended use: lifting per-basis-pair stage equalities to the WHOLE QPE-prefix density.  It is
  the "helper C" mechanism toward the measured-QPE `h_stage`; the remaining walls — the
  prefix-support decomposition and the routed-vs-reversible per-pair match — are NOT addressed
  here (this file only supplies the linearity lift, given per-pair agreement as a hypothesis).

  `#verify_clean` on both deliverables enforces axioms ⊆ {propext, Classical.choice, Quot.sound}.
-/
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Verifier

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
