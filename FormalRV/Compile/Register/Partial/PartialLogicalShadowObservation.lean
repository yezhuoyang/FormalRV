import FormalRV.Compile.Register.Partial.PartialLogicalCross

/-!
# Zero shadows realize the sparse logical observation

This module proves that zero shadows realize exactly the existing sparse logical observation, on
arbitrary input operators. It defines the shadow extension `extend` (`extend_entry`) and the shadowed
observation `observe`, and proves `correct`. This is a quantum partial-trace identity, not just
agreement on classical basis bits.
-/

namespace FormalRV.Compile.PartialLogicalShadowObservation

open PartialLogicalLayout SystemTensorEmbedding SystemTensorPermutation PreparationExecution
open scoped Matrix BigOperators Kronecker

theorem basis_zero {n : Nat} (σ : Equiv.Perm (Fin n)) : basisPerm σ 0 = 0 := by
  apply finFunctionFinEquiv.symm.injective
  funext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  rw [basisPerm_bit, PartialLogicalShadow.zero_bit, PartialLogicalShadow.zero_bit]

variable {sourceWidth storageWidth : Nat}
  {ports : Fin sourceWidth → Option (Fin storageWidth)}

theorem source_zero : PartialLogicalObservation.sourceIndex ports (0, 0) = 0 := by
  have hp (a b : Nat) : paddingIndex a b (0, 0) = 0 := by
    apply Fin.ext
    simp [paddingIndex_val]
  change finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (source_capacity ports)))
    (basisPerm (sourceLayout ports).permutation
    (paddingIndex (support ports).length (sourceWidth - (support ports).length) (0, 0))) = 0
  rw [hp, basis_zero]
  rfl

theorem source_eq_zero (h : Fin (2 ^ (sourceWidth - (support ports).length)))
    (a : Fin (2 ^ (support ports).length)) :
    PartialLogicalObservation.sourceIndex ports (h, a) = 0 ↔ h = 0 ∧ a = 0 := by
  have he : PartialLogicalObservation.sourceIndex ports (h, a) =
      PartialLogicalObservation.sourceIndex ports (0, 0) ↔ (h, a) = (0, 0) :=
    (PartialLogicalObservation.sourceIndex ports).injective.eq_iff
  simpa only [source_zero, Prod.mk.injEq] using! he

noncomputable def extend (ρ : Matrix (Fin (2 ^ storageWidth)) (Fin (2 ^ storageWidth)) ℂ) :
    Matrix (Fin (2 ^ (storageWidth + sourceWidth)))
      (Fin (2 ^ (storageWidth + sourceWidth))) ℂ :=
  (ρ ⊗ₖ pureDensity (fun i : Fin (2 ^ sourceWidth) ↦ if i = 0 then 1 else 0)).submatrix
    (paddingIndex storageWidth sourceWidth).symm (paddingIndex storageWidth sourceWidth).symm

theorem extend_entry (ρ : Matrix (Fin (2 ^ storageWidth)) (Fin (2 ^ storageWidth)) ℂ)
    (i j : Fin (2 ^ storageWidth)) (a b : Fin (2 ^ sourceWidth)) :
    extend ρ (paddingIndex storageWidth sourceWidth (i, a))
        (paddingIndex storageWidth sourceWidth (j, b)) =
      if a = 0 ∧ b = 0 then ρ i j else 0 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [extend, pureDensity, ha, hb]

noncomputable def observe (c : Certificate ports)
    (ρ : Matrix (Fin (2 ^ (storageWidth + sourceWidth)))
      (Fin (2 ^ (storageWidth + sourceWidth))) ℂ) :=
  BlockObservation.reduce (ρ.submatrix (PartialLogicalSwapBits.index ports c)
    (PartialLogicalSwapBits.index ports c))

theorem correct (c : Certificate ports)
    (ρ : Matrix (Fin (2 ^ storageWidth)) (Fin (2 ^ storageWidth)) ℂ) :
    observe c (extend ρ) = PartialLogicalReduction.run c ρ := by
  ext i j
  obtain ⟨⟨ha, a⟩, rfl⟩ := (PartialLogicalObservation.sourceIndex ports).surjective i
  obtain ⟨⟨hb, b⟩, rfl⟩ := (PartialLogicalObservation.sourceIndex ports).surjective j
  rw [PartialLogicalReduction.entry]
  unfold observe BlockObservation.reduce
  have he := Fintype.sum_equiv (PartialLogicalReduction.index c)
    (fun h ↦ extend ρ
      (PartialLogicalSwapBits.index ports c (PartialLogicalReduction.index c h,
        PartialLogicalObservation.sourceIndex ports (ha, a)))
      (PartialLogicalSwapBits.index ports c (PartialLogicalReduction.index c h,
        PartialLogicalObservation.sourceIndex ports (hb, b))))
    (fun h ↦ extend ρ
      (PartialLogicalSwapBits.index ports c (h,
        PartialLogicalObservation.sourceIndex ports (ha, a)))
      (PartialLogicalSwapBits.index ports c (h,
        PartialLogicalObservation.sourceIndex ports (hb, b)))) (fun _ ↦ rfl)
  simp only [Matrix.submatrix_apply]
  rw [← he, Fintype.sum_prod_type]
  simp only [PartialLogicalCross.index, extend_entry, source_eq_zero]
  by_cases hha : ha = 0 <;> by_cases hhb : hb = 0 <;> simp [hha, hhb]

#verify_clean basis_zero
#verify_clean source_zero
#verify_clean source_eq_zero
#verify_clean extend_entry
#verify_clean correct

end FormalRV.Compile.PartialLogicalShadowObservation
