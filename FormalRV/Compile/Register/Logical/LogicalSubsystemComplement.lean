import FormalRV.Compile.Register.Partial.PartialLogicalShadow

/-!
# Wire permutations that fix the selected source ports

This module shows that a wire permutation fixing the selected source ports acts only on their
complement. It defines the induced permutation of the hidden wires (`remaining`, `remaining_placed`,
`remaining_injective`, `permutation`, with `outside` placing hidden wires after the active ones) and
proves `basis`: the permutation's basis action can change hidden coordinates without changing source
bits.
-/

namespace FormalRV.Compile.LogicalSubsystemComplement

open SystemTensorEmbedding SystemTensorPermutation

variable {active hidden : Nat} (σ : Equiv.Perm (Fin (active + hidden)))
  (fixed : ∀ i : Fin active, σ (i.castAdd hidden) = i.castAdd hidden)

include fixed

theorem outside (i : Fin hidden) : active ≤ (σ (i.natAdd active)).val := by
  by_contra hn
  have hi : (σ (i.natAdd active)).val < active := by omega
  let j : Fin active := ⟨(σ (i.natAdd active)).val, hi⟩
  have he : σ (j.castAdd hidden) = σ (i.natAdd active) := by
    rw [fixed j]
    rfl
  have hv := congrArg Fin.val (σ.injective he)
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  have hj := j.isLt
  omega

def remaining (i : Fin hidden) : Fin hidden :=
  ⟨(σ (i.natAdd active)).val - active, by
    have hlo := outside σ fixed i
    have hhi := (σ (i.natAdd active)).isLt
    omega⟩

theorem remaining_placed (i : Fin hidden) :
    (remaining σ fixed i).natAdd active = σ (i.natAdd active) := by
  apply Fin.ext
  have h := outside σ fixed i
  simp only [remaining, Fin.val_natAdd]
  omega

theorem remaining_injective : Function.Injective (remaining σ fixed) := by
  intro i j he
  have hv := congrArg (Fin.natAdd active) he
  rw [remaining_placed, remaining_placed] at hv
  simpa using! σ.injective hv

noncomputable def permutation : Equiv.Perm (Fin hidden) :=
  Equiv.ofBijective (remaining σ fixed)
    ⟨remaining_injective σ fixed, Finite.surjective_of_injective (remaining_injective σ fixed)⟩

theorem basis (h : Fin (2 ^ hidden)) (l : Fin (2 ^ active)) :
    basisPerm σ (paddingIndex active hidden (l, h)) =
      paddingIndex active hidden (l, basisPerm (permutation σ fixed) h) := by
  apply finFunctionFinEquiv.symm.injective
  funext j
  obtain ⟨i, rfl⟩ := σ.surjective j
  rw [basisPerm_bit]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [fixed, PartialLogicalShadow.padding_low, PartialLogicalShadow.padding_low]
  · rw [← remaining_placed σ fixed b, PartialLogicalShadow.padding_high,
      PartialLogicalShadow.padding_high]
    exact (basisPerm_bit (permutation σ fixed) h b).symm

#verify_clean outside
#verify_clean remaining_placed
#verify_clean remaining_injective
#verify_clean permutation
#verify_clean basis

end FormalRV.Compile.LogicalSubsystemComplement
