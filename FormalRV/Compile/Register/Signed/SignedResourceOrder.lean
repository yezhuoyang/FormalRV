import FormalRV.Compile.Register.Signed.SignedResourceChart
import FormalRV.Compile.Preparation.MagicStatePermutation
import FormalRV.Compile.Register.Inventory.InventoryBlockChart
import FormalRV.Compile.Register.Partial.PartialLogicalShadow

/-!
# Resource block order converted to source port order

This module gives the exact conversion from resource block order to source little-endian port order.
It defines the per-species port permutation `order` and the reader `read`, and proves `read_logical`
and `named_ket`. The CCZ tensor index reverses its three port bits (`triple_bits`); its joint ket is
invariant under that reversal.
-/

namespace FormalRV.Compile.SignedResourceOrder

open PreparationExecution SystemTensorEmbedding SystemTensorPermutation
open FormalRV.QParamPPM

theorem one_bit (i : Fin 2) : finFunctionFinEquiv.symm i (0 : Fin 1) = i := by
  revert i
  decide +kernel

theorem logical_low {k : Nat} (hk : 0 < k) (h : Fin (2 ^ (k - 1))) (a : Fin 2) :
    finFunctionFinEquiv.symm (SignedResourceObservation.logicalSplit hk (h, a)) ⟨0, hk⟩ = a := by
  have he : 1 + (k - 1) = k := by omega
  have hi : SignedResourceObservation.logicalSplit hk (h, a) =
      finCongr (congrArg (2 ^ ·) he) (paddingIndex 1 (k - 1) (a, h)) := by
    apply Fin.ext
    change a.val + 2 * h.val = (paddingIndex 1 (k - 1) (a, h)).val
    exact (paddingIndex_val 1 (k - 1) a h).symm
  rw [hi]
  change finFunctionFinEquiv.symm
    (finCongr (congrArg (2 ^ ·) he) (paddingIndex 1 (k - 1) (a, h)))
      (finCongr he ((0 : Fin 1).castAdd (k - 1))) = a
  rw [InventoryBlockChart.cast_bit, PartialLogicalShadow.padding_low, one_bit]

def order : (species : MagicSpecies) → Equiv.Perm (Fin (arity species))
  | .cczState => Equiv.swap (0 : Fin 3) (2 : Fin 3)
  | .tState | .yState => Equiv.refl _

theorem triple_bits (j : Fin 8) (i : Fin 3) :
    (![SignedCCZObservation.tripleIndex.symm j |>.1,
        SignedCCZObservation.tripleIndex.symm j |>.2.1,
        SignedCCZObservation.tripleIndex.symm j |>.2.2] i) =
      finFunctionFinEquiv.symm (basisPerm (order .cczState) j) i := by
  have h : ∀ (j : Fin 8) (i : Fin 3),
      (![SignedCCZObservation.tripleIndex.symm j |>.1,
          SignedCCZObservation.tripleIndex.symm j |>.2.1,
          SignedCCZObservation.tripleIndex.symm j |>.2.2] i) =
        finFunctionFinEquiv.symm (basisPerm (Equiv.swap (0 : Fin 3) (2 : Fin 3)) j) i := by
    decide +kernel
  exact h j i

def read {k : Nat} (hk : 0 < k) (species : MagicSpecies)
    (state : BlockEncoding.Space (Fin (2 ^ k)) (arity species)) : Fin (2 ^ arity species) :=
  finFunctionFinEquiv (fun i ↦ finFunctionFinEquiv.symm (BlockRegister.blockAt state i) ⟨0, hk⟩)

theorem read_logical {k : Nat} (hk : 0 < k) (species : MagicSpecies)
    (hidden : SignedResourceChart.Hidden k species) (j : Fin (2 ^ arity species)) :
    read hk species (SignedResourceChart.logical hk species (hidden, j)) =
      basisPerm (order species) j := by
  apply finFunctionFinEquiv.symm.injective
  funext i
  simp only [read, Equiv.symm_apply_apply]
  cases species with
  | tState | yState =>
    have hi : i = (0 : Fin 1) :=
      (show ∀ a b : Fin 1, a = b from fun _ _ ↦ Subsingleton.elim _ _) _ _
    subst i
    refine (logical_low hk hidden j).trans ?_
    exact ((basisPerm_bit (Equiv.refl (Fin 1)) j 0).trans (one_bit j)).symm
  | cczState =>
    have ht := triple_bits j i
    fin_cases i
    · change finFunctionFinEquiv.symm (SignedResourceObservation.logicalSplit hk
        (hidden.1, (SignedCCZObservation.tripleIndex.symm j).1)) ⟨0, hk⟩ = _
      rw [logical_low]
      exact ht
    · change finFunctionFinEquiv.symm (SignedResourceObservation.logicalSplit hk
        (hidden.2.1, (SignedCCZObservation.tripleIndex.symm j).2.1)) ⟨0, hk⟩ = _
      rw [logical_low]
      exact ht
    · change finFunctionFinEquiv.symm (SignedResourceObservation.logicalSplit hk
        (hidden.2.2, (SignedCCZObservation.tripleIndex.symm j).2.2)) ⟨0, hk⟩ = _
      rw [logical_low]
      exact ht

theorem named_ket {k : Nat} (hk : 0 < k) (species : MagicSpecies)
    (hidden : SignedResourceChart.Hidden k species) (j : Fin (2 ^ arity species)) :
    ket species (read hk species (SignedResourceChart.logical hk species (hidden, j))) =
      ket species j := by
  rw [read_logical]
  exact MagicStatePermutation.ket_invariant species (order species) j

#verify_clean one_bit
#verify_clean logical_low
#verify_clean triple_bits
#verify_clean read_logical
#verify_clean named_ket

end FormalRV.Compile.SignedResourceOrder
