import FormalRV.Compile.System.Protocol.SystemTensorPermutation

/-!
# Constant-size wire placement for two-wire certificates

This module places local two-wire certificates at distinct selected addresses. `permutation` uses two
swaps to extend the two addresses to a permutation (`first`, `second`), and `extend` and `row_reindex`
transport Pauli rows along it; no factorial layout search or matrix enumeration is used.
`reversed_pair` and `distant_pair` are concrete checks.
-/

namespace FormalRV.Compile.EncoderWirePlacement

open Matrix FormalRV.Framework.PauliSem FormalRV.PauliRotation
open SignedPauliMatrix SystemTensorPermutation

def permutation {n : Nat} (c t : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) :=
  (Equiv.swap 0 c).trans (Equiv.swap ((Equiv.swap 0 c) 1) t)

theorem first {n : Nat} (c t : Fin (n + 2)) (h : c ≠ t) : permutation c t 0 = c := by
  have hn : c ≠ (Equiv.swap 0 c) 1 := by
    intro he
    have hh : (Equiv.swap 0 c) 0 = (Equiv.swap 0 c) 1 := by simpa using! he
    have := (Equiv.swap 0 c).injective hh
    have := congrArg Fin.val this
    simp at this
  simp only [permutation, Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hn h

theorem second {n : Nat} (c t : Fin (n + 2)) : permutation c t 1 = t := by
  simp [permutation]

def extend {n : Nat} (f : Fin n → Pauli) (i : Nat) : Pauli :=
  if h : i < n then f ⟨i, h⟩ else .I

theorem extend_at {n : Nat} (f : Fin n → Pauli) (i : Fin n) : extend f i.val = f i := by
  simp [extend, i.isLt]

theorem row_reindex {n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → Pauli) (s : ℂ) :
    Matrix.reindex (basisPerm σ) (basisPerm σ)
        (s • opsMat n (fun i ↦ pauliBQ (extend (fun j ↦ f (σ j)) i))) =
      s • opsMat n (fun i ↦ pauliBQ (extend f i)) := by
  apply scalar_opsMat_reindex
  intro i
  simp only [extend_at]

theorem reversed_pair : permutation (1 : Fin 5) 0 0 = 1 ∧
    permutation (1 : Fin 5) 0 1 = 0 := by decide +kernel

theorem distant_pair : permutation (624 : Fin 625) 17 0 = 624 ∧
    permutation (624 : Fin 625) 17 1 = 17 := by decide +kernel

#verify_clean first
#verify_clean second
#verify_clean extend_at
#verify_clean row_reindex
#verify_clean reversed_pair
#verify_clean distant_pair

end FormalRV.Compile.EncoderWirePlacement
