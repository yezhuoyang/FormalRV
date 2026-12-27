import FormalRV.Compile.System.Protocol.SystemTensorPermutation
import FormalRV.Compile.Execution.Preparation.PreparationExecution

/-!
# Port permutation invariance of named magic states

Named one-port resources and the joint CCZ ket are invariant under port permutations (`ket_invariant`, with
`ccz_all_ones` and `ccz_index` for CCZ). This permits explicit conversion between tensor ordering and source
destination bit ordering.
-/

namespace FormalRV.Compile.MagicStatePermutation

open FormalRV.QParamPPM PreparationExecution SystemTensorPermutation

theorem ccz_all_ones (σ : Equiv.Perm (Fin 3)) : basisPerm σ (7 : Fin 8) = 7 := by
  have he : finFunctionFinEquiv (fun _ : Fin 3 ↦ (1 : Fin 2)) = (7 : Fin 8) := by
    decide +kernel
  rw [← he, basisPerm_encode]

theorem ccz_index (σ : Equiv.Perm (Fin 3)) (i : Fin 8) :
    (basisPerm σ i).val = 7 ↔ i.val = 7 := by
  have he : basisPerm σ i = basisPerm σ (7 : Fin 8) ↔ i = 7 := (basisPerm σ).injective.eq_iff
  rw [ccz_all_ones] at he
  simpa [Fin.ext_iff] using! he

theorem ket_invariant (species : MagicSpecies) (σ : Equiv.Perm (Fin (arity species)))
    (i : Fin (2 ^ arity species)) : ket species (basisPerm σ i) = ket species i := by
  cases species with
  | tState | yState =>
    apply congrArg _
    have he : σ = Equiv.refl (Fin 1) := Equiv.ext (fun _ ↦
      (show ∀ a b : Fin 1, a = b from fun a b ↦ Subsingleton.elim a b) _ _)
    change basisPerm σ i = i
    rw [he]
    simpa only [basisPerm, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_def] using! finFunctionFinEquiv.apply_symm_apply i
  | cczState =>
    have hl (a b : Fin 8) (h : a.val = 7 ↔ b.val = 7) :
        ((if a.val = 7 then -1 else 1) : ℂ) / Real.sqrt 8 =
          (if b.val = 7 then -1 else 1) / Real.sqrt 8 := by simp only [h]
    exact hl _ _ (ccz_index σ i)

#verify_clean ccz_all_ones
#verify_clean ccz_index
#verify_clean ket_invariant

end FormalRV.Compile.MagicStatePermutation
