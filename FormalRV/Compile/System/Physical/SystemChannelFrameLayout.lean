import FormalRV.Compile.System.Physical.SystemChannelFrame
import FormalRV.Compile.Preparation.PreparationLayout

/-! Caller framing under an explicit physical coordinate chart. The existing Kraus transport
relabels both input and output and preserves the full joint state, including caller coherence. -/
namespace FormalRV.Compile.SystemChannelFrameLayout

set_option autoImplicit false

open Matrix PreparationExecution ObservedPreparationExecution PreparationLayout
open scoped Kronecker BigOperators

variable {P L P' L' S : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  [Fintype S] [DecidableEq S]

theorem transport_run (a : Kraus P L) (out : L' ≃ L) (input : P' ≃ P)
    (ρ : Matrix P' P' ℂ) :
    (transport a out input).run ρ =
      (a.run (ρ.submatrix input.symm input.symm)).submatrix out out := by
  have entry (K : Matrix L P ℂ) :
      K.submatrix out input * ρ * (K.submatrix out input)ᴴ =
        (K * (ρ.submatrix input.symm input.symm) * Kᴴ).submatrix out out := by
    have rebuild : ρ = (ρ.submatrix input.symm input.symm).submatrix input input := by
      simp
    conv_lhs => rw [rebuild]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Kraus.run, transport, entry, Matrix.sum_apply, Matrix.submatrix_apply]
  rfl

noncomputable def atLayout (a : Kraus P P) (chart : L ≃ S × P) : Kraus L L :=
  transport (SystemChannelFrame.frame a) chart chart

theorem atLayout_run (a : Kraus P P) (chart : L ≃ S × P) (ρ : Matrix L L ℂ) :
    (atLayout a chart).run ρ =
      (SystemChannelFrame.lift a.run (ρ.submatrix chart.symm chart.symm)).submatrix
        chart chart := by
  rw [atLayout, transport_run, SystemChannelFrame.frame_run]

theorem replacement (a : Kraus P P) (chart : L ≃ S × P) (prepared : Matrix P P ℂ)
    (contract : ∀ σ, a.run σ = trace σ • prepared) (ρ : Matrix L L ℂ) :
    (atLayout a chart).run ρ =
      (partialTrace (ρ.submatrix chart.symm chart.symm) ⊗ₖ prepared).submatrix chart chart := by
  rw [atLayout_run, SystemChannelFrame.replacement _ _ contract]

#verify_clean transport_run
#verify_clean atLayout_run
#verify_clean replacement

end FormalRV.Compile.SystemChannelFrameLayout
