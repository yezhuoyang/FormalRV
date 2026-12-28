import FormalRV.Compile.System.Protocol.SystemSurgeryTensor
import Mathlib.Algebra.BigOperators.Fin

/-!
# Wire permutations for Pauli tensor matrices

This module defines wire permutations for the existing Pauli tensor matrices. The standard
finite-function equivalence encodes wire i with weight 2^i, matching `opsMat`'s little-endian
convention (`encode_succ`), and matrix entries factor into the existing single-wire Pauli entries
(`opsMat_basis_product`). `basisPerm` moves basis states along a wire permutation
(`basisPerm_encode`, `basisPerm_symm_encode`, `basisPerm_bit`), so reindexing both matrix indices
transports any matching permutation of those Paulis, with scalars intact (`opsMat_reindex`,
`scalar_opsMat_reindex`). This is a change of coordinates, not a physical SWAP or an execution
interpreter.
-/

namespace FormalRV.Compile.SystemTensorPermutation

open Matrix FormalRV.PauliRotation FormalRV.BQCode
open scoped BigOperators

/-- Splitting off wire zero agrees with the existing low-bit tensor recursion. -/
theorem encode_succ (n : Nat) (bits : Fin (n + 1) → Fin 2) :
    finFunctionFinEquiv bits =
      finProdFinEquiv (finFunctionFinEquiv (fun i : Fin n ↦ bits i.succ), bits 0) := by
  apply Fin.ext
  simp only [finFunctionFinEquiv_apply, finProdFinEquiv_apply_val, Fin.sum_univ_succ,
    Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
  simp only [← mul_assoc, ← Finset.sum_mul]
  omega

/-- Every tensor entry is the product of its individual wire entries at the same bit labels. -/
theorem opsMat_basis_product (n : Nat) (f : Nat → Pauli) (row col : Fin n → Fin 2) :
    opsMat n f (finFunctionFinEquiv row) (finFunctionFinEquiv col) =
      ∏ i : Fin n, (f i.val).toMatrix (row i) (col i) := by
  induction n generalizing f with
  | zero =>
      have same : row = col := funext fun i ↦ Fin.elim0 i
      subst col
      simp [opsMat_zero]
  | succ n ih =>
      rw [encode_succ n row, encode_succ n col, opsMat_succ_apply, ih,
        Fin.prod_univ_succ]
      exact mul_comm _ _

/-- Old wire i moves to wire σ i; the new bit at j is the old bit at σ⁻¹ j. -/
def basisPerm {n : Nat} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 ^ n)) :=
  finFunctionFinEquiv.symm.trans
    ((Equiv.arrowCongr σ (Equiv.refl (Fin 2))).trans finFunctionFinEquiv)

theorem basisPerm_encode {n : Nat} (σ : Equiv.Perm (Fin n)) (bits : Fin n → Fin 2) :
    basisPerm σ (finFunctionFinEquiv bits) =
      finFunctionFinEquiv (fun i ↦ bits (σ.symm i)) := by
  simp [basisPerm, Equiv.arrowCongr, Function.comp_def]

theorem basisPerm_symm_encode {n : Nat} (σ : Equiv.Perm (Fin n))
    (bits : Fin n → Fin 2) :
    (basisPerm σ).symm (finFunctionFinEquiv bits) =
      finFunctionFinEquiv (fun i ↦ bits (σ i)) := by
  simp [basisPerm, Equiv.arrowCongr, Function.comp_def]

/-- The encoded output retains each input bit at its exact permuted wire address. -/
theorem basisPerm_bit {n : Nat} (σ : Equiv.Perm (Fin n)) (state : Fin (2 ^ n))
    (i : Fin n) :
    finFunctionFinEquiv.symm (basisPerm σ state) (σ i) =
      finFunctionFinEquiv.symm state i := by
  obtain ⟨bits, rfl⟩ := finFunctionFinEquiv.surjective state
  simp [basisPerm_encode]

/-- Matching wire labels transport the same operator under simultaneous row/column reindexing. -/
theorem opsMat_reindex {n : Nat} (σ : Equiv.Perm (Fin n)) (f g : Nat → Pauli)
    (matching : ∀ i : Fin n, g (σ i).val = f i.val) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (opsMat n f) = opsMat n g := by
  ext row col
  obtain ⟨a, rfl⟩ := finFunctionFinEquiv.surjective row
  obtain ⟨b, rfl⟩ := finFunctionFinEquiv.surjective col
  change opsMat n f ((basisPerm σ).symm (finFunctionFinEquiv a))
      ((basisPerm σ).symm (finFunctionFinEquiv b)) = _
  rw [basisPerm_symm_encode, basisPerm_symm_encode, opsMat_basis_product,
    opsMat_basis_product]
  apply Fintype.prod_equiv σ
  intro i
  rw [matching i]

/-- In particular all four signed Pauli phases survive the same coordinate transport. -/
theorem scalar_opsMat_reindex {n : Nat} (σ : Equiv.Perm (Fin n))
    (f g : Nat → Pauli) (matching : ∀ i : Fin n, g (σ i).val = f i.val) (scalar : ℂ) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (scalar • opsMat n f) =
      scalar • opsMat n g := by
  change Matrix.reindexAlgEquiv ℂ ℂ (basisPerm σ) (scalar • opsMat n f) = _
  rw [map_smul]
  exact congrArg (scalar • ·) (opsMat_reindex σ f g matching)

/-- A nonidentity control fixes the wire-direction convention without evaluating a matrix. -/
theorem swaps_two_basis_bits :
    basisPerm (Equiv.swap (0 : Fin 2) 1) (1 : Fin (2 ^ 2)) = 2 ∧
      basisPerm (Equiv.swap (0 : Fin 2) 1) (2 : Fin (2 ^ 2)) = 1 := by decide +kernel

#verify_clean encode_succ
#verify_clean opsMat_basis_product
#verify_clean basisPerm_encode
#verify_clean basisPerm_symm_encode
#verify_clean basisPerm_bit
#verify_clean opsMat_reindex
#verify_clean scalar_opsMat_reindex
#verify_clean swaps_two_basis_bits

end FormalRV.Compile.SystemTensorPermutation
