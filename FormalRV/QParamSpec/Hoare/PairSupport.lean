import FormalRV.QParamSpec.Hoare.Cells

/-!
# Support proofs from measurement-weighted pair actions

This module proves support for channels whose pair action includes measurement coefficients. The
conversion uses the basis expansion and the projector entry theorem (`satCells_smul`,
`satCells_sum`, `satCells_outerOf`), giving `triple_of_pair_support` and `eval_eq_of_pair_on_cells`.
It does not treat a proof on diagonal basis states as a proof on arbitrary density matrices.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail
open Matrix

theorem satCells_smul {dim : Nat} {L : List (Nat × Bool)} {ρ : DensityMat dim}
    (z : ℂ) (h : satCells dim L ρ) : satCells dim L (z • ρ) := by
  unfold satCells at h ⊢
  simp only [Matrix.mul_smul, Matrix.smul_mul, h]

theorem satCells_sum {dim : Nat} {L : List (Nat × Bool)} {ι : Type}
    (S : Finset ι) (ρ : ι → DensityMat dim)
    (h : ∀ i ∈ S, satCells dim L (ρ i)) : satCells dim L (∑ i ∈ S, ρ i) := by
  classical
  unfold satCells
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi => h i hi)

theorem satCells_outerOf {dim : Nat} (L : List (Nat × Bool))
    (hL : ∀ p ∈ L, p.1 < dim) (f g : Nat → Bool)
    (hf : ∀ p ∈ L, f p.1 = p.2) (hg : ∀ p ∈ L, g p.1 = p.2) :
    satCells dim L (outerOf dim f g) := by
  unfold satCells
  rw [conj_outerOf_of_scalarAction dim _ _ (cellsProj_mul_f_to_vec dim L hL),
    (cellsInd_eq_one_iff _ _).mpr hf, (cellsInd_eq_one_iff _ _).mpr hg,
    star_one, one_mul, one_smul]

/-- Full pair support, including off-diagonal entries, implies the universal local contract.
No unitary or normalization premise is needed: the given command already has `c_eval`'s
linear channel semantics. The postcondition may be weaker than an exact pair action. -/
theorem triple_of_pair_support {dim : Nat} (C : BaseCom dim)
    (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hpair : ∀ f g : Nat → Bool,
      (∀ p ∈ L, f p.1 = p.2) → (∀ p ∈ L, g p.1 = p.2) →
        satCells dim M (c_eval C (outerOf dim f g))) :
    Triple (satCells dim L) C (satCells dim M) := by
  intro ρ hρ
  rw [expand_outerOf dim ρ, c_eval_finset_sum]
  apply satCells_sum
  intro i _
  rw [c_eval_finset_sum]
  apply satCells_sum
  intro j _
  rw [c_eval_smul]
  by_cases hij : cellsInd L (labelOf dim i) = 1 ∧ cellsInd L (labelOf dim j) = 1
  · exact satCells_smul _ (hpair _ _ ((cellsInd_eq_one_iff _ _).mp hij.1)
      ((cellsInd_eq_one_iff _ _).mp hij.2))
  · have he := entries_of_stab dim _ _ (cellsProj_mul_f_to_vec dim L hL) ρ hρ i j
    rw [star_cellsInd] at he
    have hz : ρ i j = 0 := by
      rcases not_and_or.mp hij with hi | hj
      · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he
        exact he
      · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he
        exact he
    simp only [hz, zero_smul, satCells, Matrix.mul_zero, Matrix.zero_mul]

/-- Exact pair actions extend to every density matrix supported on the input cells.
The target is a linear map, so this preserves all off-diagonal entries and coefficients. -/
theorem eval_eq_of_pair_on_cells {dim : Nat} (C : BaseCom dim)
    (F : DensityMat dim →ₗ[ℂ] DensityMat dim)
    (L : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hpair : ∀ f g : Nat → Bool,
      (∀ p ∈ L, f p.1 = p.2) → (∀ p ∈ L, g p.1 = p.2) →
        c_eval C (outerOf dim f g) = F (outerOf dim f g))
    (ρ : DensityMat dim) (hρ : satCells dim L ρ) : c_eval C ρ = F ρ := by
  classical
  conv_lhs => rw [expand_outerOf dim ρ]
  conv_rhs => rw [expand_outerOf dim ρ]
  simp only [c_eval_finset_sum, map_sum, c_eval_smul, map_smul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : cellsInd L (labelOf dim i) = 1 ∧ cellsInd L (labelOf dim j) = 1
  · rw [hpair _ _ ((cellsInd_eq_one_iff _ _).mp hij.1)
      ((cellsInd_eq_one_iff _ _).mp hij.2)]
  · have he := entries_of_stab dim _ _ (cellsProj_mul_f_to_vec dim L hL) ρ hρ i j
    rw [star_cellsInd] at he
    have hz : ρ i j = 0 := by
      rcases not_and_or.mp hij with hi | hj
      · rw [cellsInd_eq_zero_of_ne_one _ _ hi, zero_mul, zero_mul] at he
        exact he
      · rw [cellsInd_eq_zero_of_ne_one _ _ hj, mul_zero, zero_mul] at he
        exact he
    simp only [hz, zero_smul]

#verify_clean satCells_smul
#verify_clean satCells_sum
#verify_clean satCells_outerOf
#verify_clean triple_of_pair_support
#verify_clean eval_eq_of_pair_on_cells

end FormalRV.QParamSpec.Hoare
