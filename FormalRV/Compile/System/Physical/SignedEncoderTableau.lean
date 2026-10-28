import FormalRV.Compile.System.Physical.SignedEncoderTensor
import FormalRV.Compile.System.Physical.EncoderWirePlacement

/-!
# Arbitrary-width signed Pauli tableau rows

This module defines arbitrary-width signed Pauli rows (`Row`) with bounded, distinct addressed local
Clifford updates (`Instruction`, `update`). The semantic function reuses `opsMat` (`observable`,
`matrix`); `update_transport`, `localLaw` and `word` show that every finite addressed word is
interpreted by the established chronological matrix product. Local proof composition neither expands a
statevector nor assumes unsigned spectators. OCaml array correspondence is a separate refinement step.
-/

namespace FormalRV.Compile.SignedEncoderTableau

open Matrix FormalRV.Framework.PauliSem FormalRV.PauliRotation
open SignedPauliMatrix SystemTensorPermutation EncoderWirePlacement
open scoped Kronecker

abbrev Row (n : Nat) := Phase × (Fin (n + 2) → Pauli)

structure Instruction (n : Nat) where
  control : Fin (n + 2)
  target : Fin (n + 2)
  distinct : control ≠ target
  gate : SignedEncoderWord.Step

noncomputable def observable {n : Nat} (r : Row n) :=
  phaseScalar r.1 • opsMat (n + 2) (fun i ↦ pauliBQ (extend r.2 i))

def update {n : Nat} (r : Row n) (a : Instruction n) : Row n :=
  let q := SignedEncoderWord.update (.plus, r.2 a.control, r.2 a.target) a.gate
  (r.1.mul q.1, fun i ↦
    if i = a.control then q.2.1 else if i = a.target then q.2.2 else r.2 i)

noncomputable def matrix {n : Nat} (a : Instruction n) :=
  Matrix.reindex (basisPerm (permutation a.control a.target))
    (basisPerm (permutation a.control a.target)) (SignedEncoderTensor.placed n a.gate)

theorem update_transport {n : Nat} (r : Row n) (a : Instruction n) (i : Fin (n + 2)) :
    extend (update r a).2 ((permutation a.control a.target) i).val =
      SignedEncoderTensor.letters
        (extend (fun j ↦ r.2 ((permutation a.control a.target) j))) a.gate i.val := by
  let σ := permutation a.control a.target
  have hc : σ 0 = a.control := first _ _ a.distinct
  have ht : σ 1 = a.target := second _ _
  have hc' : extend (fun j ↦ r.2 (σ j)) 0 = r.2 a.control := by
    change extend (fun j ↦ r.2 (σ j)) (0 : Fin (n + 2)).val = _
    rw [extend_at, hc]
  have ht' : extend (fun j ↦ r.2 (σ j)) 1 = r.2 a.target := by
    change extend (fun j ↦ r.2 (σ j)) (1 : Fin (n + 2)).val = _
    rw [extend_at, ht]
  change extend (update r a).2 (σ i).val =
    SignedEncoderTensor.letters (extend (fun j ↦ r.2 (σ j))) a.gate i.val
  rw [extend_at]
  by_cases h0 : i = 0
  · subst i
    simp [update, SignedEncoderTensor.letters, hc, hc', ht']
  by_cases h1 : i = 1
  · subst i
    simp [update, SignedEncoderTensor.letters, ht, hc', ht', Ne.symm a.distinct]
  have nc : σ i ≠ a.control := by rw [← hc]; exact fun h ↦ h0 (σ.injective h)
  have nt : σ i ≠ a.target := by rw [← ht]; exact fun h ↦ h1 (σ.injective h)
  have ni0 : i.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have ni1 : i.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
  simp [update, SignedEncoderTensor.letters, nc, nt, ni0, ni1, extend_at]

theorem localLaw {n : Nat} (a : Instruction n) (r : Row n) :
    matrix a * observable r * (matrix a)ᴴ = observable (update r a) := by
  let σ := permutation a.control a.target
  let f := extend (fun i ↦ r.2 (σ i))
  have hc : f 0 = r.2 a.control := by
    change extend (fun i ↦ r.2 (σ i)) (0 : Fin (n + 2)).val = _
    rw [extend_at, first _ _ a.distinct]
  have ht : f 1 = r.2 a.target := by
    change extend (fun i ↦ r.2 (σ i)) (1 : Fin (n + 2)).val = _
    rw [extend_at, second]
  have localRule := SignedEncoderTensor.placed_conjugation n a.gate f
  have scaled : SignedEncoderTensor.placed n a.gate *
        (phaseScalar r.1 • opsMat (n + 2) (fun i ↦ pauliBQ (f i))) *
        (SignedEncoderTensor.placed n a.gate)ᴴ =
      phaseScalar (update r a).1 • opsMat (n + 2)
        (fun i ↦ pauliBQ (SignedEncoderTensor.letters f a.gate i)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, localRule, smul_smul]
    simp only [update, SignedEncoderWord.scalar_mul, hc, ht]
  have moved := EncoderConjugation.reindex (basisPerm σ) _ _ _ scaled
  have before := row_reindex σ r.2 (phaseScalar r.1)
  have after := scalar_opsMat_reindex σ
    (fun i ↦ pauliBQ (SignedEncoderTensor.letters f a.gate i))
    (fun i ↦ pauliBQ (extend (update r a).2 i))
    (fun i ↦ congrArg pauliBQ (update_transport r a i)) (phaseScalar (update r a).1)
  rw [before, after] at moved
  exact moved

/-- Every finite addressed word is interpreted by the established chronological matrix product. -/
theorem word {n : Nat} (gs : List (Instruction n)) (r : Row n) :
    SystemControlled.chronologicalProduct (gs.map matrix) * observable r *
        (SystemControlled.chronologicalProduct (gs.map matrix))ᴴ =
      observable (gs.foldl update r) :=
  EncoderConjugation.word matrix observable update localLaw gs r

#verify_clean update_transport
#verify_clean localLaw
#verify_clean word

end FormalRV.Compile.SignedEncoderTableau
