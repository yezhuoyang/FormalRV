import FormalRV.Compile.System.Protocol.SystemSurgery
import FormalRV.PauliRotation.Semantics.BasisAction
import Mathlib.Data.Fin.SuccPred

/-!
# Surgery carrier coordinates in the Pauli tensor convention

An appended Pauli occupies the highest numbered wire in the existing `opsMat` convention, while the
canonical surgery instrument names its carrier as the final tensor factor. This module identifies these
coordinates explicitly with `surgeryIndex`: `(data, carrier)` is encoded as `data + 2 ^ n * carrier`
(`surgeryIndex_val`, `surgeryIndex_succ`). It is a simultaneous row/column reindexing, not a physical
SWAP gate. `opsMat_highBit` and `signedMatrix_append` factor out the carrier, and
`signedMatrix_connection`, `signedMatrix_bare` and `signedMatrix_parent` give the retained connection,
bare and parent observables. All four signed phases and all appended Paulis are preserved. State and
instrument transport must use the same equivalence; this file introduces no new system-gate semantics.
-/

namespace FormalRV.Compile.SystemSurgeryTensor

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.Compile.SignedPauliMatrix FormalRV.Compile.PauliWordMatrix
open FormalRV.QEC.Semantics.Instr
open scoped Kronecker

/-- The last Pauli-list position is the high bit; the low bits retain the data's ordering. -/
def surgeryIndex (n : Nat) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans
    (finCongr (by simp [pow_succ, Nat.mul_comm]))

theorem surgeryIndex_val (n : Nat) (i : Fin (2 ^ n)) (a : Fin 2) :
    (surgeryIndex n (i, a) : Nat) = (i : Nat) + 2 ^ n * (a : Nat) := by
  simp [surgeryIndex, finProdFinEquiv_apply_val]

private theorem surgeryIndex_zero (i : Fin (2 ^ 0)) (a : Fin 2) :
    surgeryIndex 0 (i, a) = finProdFinEquiv (i, a) := by
  fin_cases i
  fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Splitting the data's low bit commutes with adjoining its highest carrier bit. -/
theorem surgeryIndex_succ (n : Nat) (i : Fin (2 ^ n)) (low a : Fin 2) :
    surgeryIndex (n + 1) (finProdFinEquiv (i, low), a) =
      finProdFinEquiv (surgeryIndex n (i, a), low) := by
  apply Fin.ext
  simp only [surgeryIndex_val, finProdFinEquiv_apply_val, pow_succ]
  ring

/-- The existing tensor interpreter depends only on its declared finite prefix. -/
theorem opsMat_congr (n : Nat) (f g : Nat → FormalRV.BQCode.Pauli)
    (h : ∀ i < n, f i = g i) : opsMat n f = opsMat n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
      have hzero : f 0 = g 0 := h 0 (by omega)
      have htail : ∀ i < n, f (i + 1) = g (i + 1) := by
        intro i hi
        exact h (i + 1) (by omega)
      rw [opsMat_succ, opsMat_succ, hzero, ih _ _ htail]

/-- The highest wire factors out after exactly the carrier/data coordinate conversion. -/
theorem opsMat_highBit (n : Nat) (f : Nat → FormalRV.BQCode.Pauli)
    (i j : Fin (2 ^ n)) (a b : Fin 2) :
    opsMat (n + 1) f (surgeryIndex n (i, a)) (surgeryIndex n (j, b)) =
      opsMat n f i j * (f n).toMatrix a b := by
  induction n generalizing f with
  | zero =>
      rw [surgeryIndex_zero, surgeryIndex_zero, opsMat_succ_apply]
      rfl
  | succ n ih =>
      obtain ⟨⟨i, lowI⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨j, lowJ⟩, rfl⟩ := finProdFinEquiv.surjective j
      rw [surgeryIndex_succ, surgeryIndex_succ, opsMat_succ_apply, ih,
        opsMat_succ_apply]
      ring

/-- Appending any Pauli preserves the full signed data operator under the explicit reindex. -/
theorem signedMatrix_append (n : Nat) (p : PauliString) (q : Pauli)
    (hp : p.ops.length = n) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (signedMatrix (n + 1) ⟨p.phase, p.ops ++ [q]⟩) =
      signedMatrix n p ⊗ₖ (pauliBQ q).toMatrix := by
  let f := fun i => pauliBQ (pauliAt ⟨p.phase, p.ops ++ [q]⟩ i)
  have hprefix : opsMat n f = opsMat n (fun i => pauliBQ (pauliAt p i)) := by
    apply opsMat_congr
    intro i hi
    simp only [f, pauliAt, List.getElem?_append_left (by omega : i < p.ops.length)]
  have hend : f n = pauliBQ q := by
    simp only [f, pauliAt]
    rw [List.getElem?_append_right (by omega : p.ops.length ≤ n)]
    simp [hp]
  ext ⟨i, a⟩ ⟨j, b⟩
  change phaseScalar p.phase * opsMat (n + 1) f
      (surgeryIndex n (i, a)) (surgeryIndex n (j, b)) =
    (phaseScalar p.phase * opsMat n (fun k => pauliBQ (pauliAt p k)) i j) *
      (pauliBQ q).toMatrix a b
  rw [opsMat_highBit, hprefix, hend]
  ring

/-- The retained connection observable becomes the canonical data-Pauli/carrier-X tensor. -/
theorem signedMatrix_connection (n : Nat) (p : PauliString) (hp : p.ops.length = n) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (signedMatrix (n + 1) (SystemSurgery.connection p)) = signedMatrix n p ⊗ₖ X1 := by
  simpa [SystemSurgery.connection, pauliBQ, FormalRV.BQCode.Pauli.toMatrix, X1] using!
    signedMatrix_append n p .X hp

/-- The retained bare observable acts only on the canonical carrier factor. -/
theorem signedMatrix_bare (n : Nat) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (signedMatrix (n + 1) (SystemSurgery.bare n)) =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ X1 := by
  have h := signedMatrix_connection n (PauliString.identity n)
    (by simp [PauliString.identity])
  rw [signedMatrix_identity] at h
  exact h

/-- A parent data check retains the carrier unchanged under the same coordinate convention. -/
theorem signedMatrix_parent (n : Nat) (p : PauliString) (hp : p.ops.length = n) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (signedMatrix (n + 1) ⟨p.phase, p.ops ++ [.I]⟩) =
      signedMatrix n p ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simpa only [pauliBQ, FormalRV.BQCode.Pauli.toMatrix_I_eq_one] using!
    signedMatrix_append n p .I hp

#verify_clean surgeryIndex_val
#verify_clean surgeryIndex_succ
#verify_clean opsMat_congr
#verify_clean opsMat_highBit
#verify_clean signedMatrix_append
#verify_clean signedMatrix_connection
#verify_clean signedMatrix_bare
#verify_clean signedMatrix_parent

end FormalRV.Compile.SystemSurgeryTensor
