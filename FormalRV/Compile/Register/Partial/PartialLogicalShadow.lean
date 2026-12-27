import FormalRV.Compile.Register.Partial.PartialLogicalLayout

/-!
# Shadow slots completing a partial source selection

This module completes a partial source selection with separate shadow slots for unbound source wires.
These are mathematical scratch coordinates for the zero-input observation proof, not emitted physical
allocations. The total selection `selection` keeps every bound port at its original storage coordinate
(`bound`), sends unbound ones to shadows (`unbound`), is injective (`injective`) and yields a full
layout `certificate` (`full_support`, `fresh_disjoint`); `basis` with `basis_bit` pads a storage basis
state with zero shadows.
-/

namespace FormalRV.Compile.PartialLogicalShadow

open PartialLogicalLayout

variable {sourceWidth storageWidth : Nat}
  (ports : Fin sourceWidth → Option (Fin storageWidth))

def selection (i : Fin sourceWidth) : Fin (storageWidth + sourceWidth) :=
  match ports i with
  | some slot => slot.castAdd sourceWidth
  | none => i.natAdd storageWidth

theorem bound (i : Fin sourceWidth) (slot : Fin storageWidth) (h : ports i = some slot) :
    selection ports i = slot.castAdd sourceWidth := by simp [selection, h]

theorem unbound (i : Fin sourceWidth) (h : ports i = none) :
    selection ports i = i.natAdd storageWidth := by simp [selection, h]

theorem injective (c : Certificate ports) : Function.Injective (selection ports) := by
  intro i j he
  cases hi : ports i with
  | none =>
    cases hj : ports j with
    | none => simpa [selection, hi, hj] using! he
    | some slot =>
      have hv := congrArg Fin.val he
      simp only [selection, hi, hj, Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
  | some slot =>
    cases hj : ports j with
    | none =>
      have hv := congrArg Fin.val he
      simp only [selection, hi, hj, Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    | some other =>
      have hs : slot = other := by simpa [selection, hi, hj] using! he
      exact c.injective i j slot hi (hs ▸ hj)

def certificate (c : Certificate ports) : Certificate (fun i ↦ some (selection ports i)) where
  injective := by
    intro i j slot hi hj
    exact injective ports c (Option.some.inj (hi.trans hj.symm))

theorem full_support : support (fun i ↦ some (selection ports i)) = List.finRange sourceWidth := by
  simp [support]

theorem fresh_disjoint (fresh : Fin storageWidth)
    (h : ∀ i, ports i ≠ some fresh) (i : Fin sourceWidth) :
    selection ports i ≠ fresh.castAdd sourceWidth := by
  intro he
  cases hi : ports i with
  | none =>
    have hv := congrArg Fin.val he
    simp only [selection, hi, Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  | some slot =>
    have hs : slot = fresh := by simpa [selection, hi] using! he
    exact h i (hs ▸ hi)

def basis (state : Fin (2 ^ storageWidth)) : Fin (2 ^ (storageWidth + sourceWidth)) :=
  SystemTensorEmbedding.paddingIndex storageWidth sourceWidth (state, 0)

theorem padding_low {a b : Nat} (left : Fin (2 ^ a)) (right : Fin (2 ^ b)) (i : Fin a) :
    finFunctionFinEquiv.symm (SystemTensorEmbedding.paddingIndex a b (left, right))
        (i.castAdd b) = finFunctionFinEquiv.symm left i := by
  obtain ⟨l, rfl⟩ := finFunctionFinEquiv.surjective left
  obtain ⟨r, rfl⟩ := finFunctionFinEquiv.surjective right
  rw [← SystemTensorEmbedding.encode_append]
  simp

theorem padding_high {a b : Nat} (left : Fin (2 ^ a)) (right : Fin (2 ^ b)) (i : Fin b) :
    finFunctionFinEquiv.symm (SystemTensorEmbedding.paddingIndex a b (left, right))
        (i.natAdd a) = finFunctionFinEquiv.symm right i := by
  obtain ⟨l, rfl⟩ := finFunctionFinEquiv.surjective left
  obtain ⟨r, rfl⟩ := finFunctionFinEquiv.surjective right
  rw [← SystemTensorEmbedding.encode_append]
  simp

theorem zero_bit {n : Nat} (i : Fin n) :
    finFunctionFinEquiv.symm (0 : Fin (2 ^ n)) i = 0 := by
  apply Fin.ext
  change 0 / 2 ^ i.val % 2 = 0
  simp

theorem basis_bit (state : Fin (2 ^ storageWidth)) (i : Fin sourceWidth) :
    finFunctionFinEquiv.symm (basis (sourceWidth := sourceWidth) state) (selection ports i) =
      match ports i with
      | some slot => finFunctionFinEquiv.symm state slot
      | none => 0 := by
  cases hi : ports i with
  | none => rw [unbound ports i hi, basis, padding_high, zero_bit]
  | some slot => rw [bound ports i slot hi, basis, padding_low]

#verify_clean bound
#verify_clean unbound
#verify_clean injective
#verify_clean certificate
#verify_clean full_support
#verify_clean fresh_disjoint
#verify_clean padding_low
#verify_clean padding_high
#verify_clean zero_bit
#verify_clean basis_bit

end FormalRV.Compile.PartialLogicalShadow
