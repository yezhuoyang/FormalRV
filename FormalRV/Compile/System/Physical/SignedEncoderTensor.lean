import FormalRV.Compile.System.Physical.SignedEncoderWord
import FormalRV.Compile.System.Protocol.SystemTensorPermutation

/-!
# Signed local encoder rules in the Pauli tensor semantics

This module places the signed local encoder rules inside the existing arbitrary-width Pauli tensor
semantics. The two selected low wires have the canonical target/control tensor order (`pairIndex`,
`tensor_pair`), and `placed` embeds a two-wire step; `placed_conjugation` and `placed_isometry` give its
laws, with arbitrary spectators retaining their full Pauli labels (`letters`), including Y. These are
matrix identities, not a new interpreter.
-/

namespace FormalRV.Compile.SignedEncoderTensor

open Matrix FormalRV.Framework.PauliSem FormalRV.PauliRotation
open SignedPauliMatrix SignedEncoderPrimitives SignedEncoderWord SystemTensorPermutation
open scoped Kronecker

def pairIndex (n : Nat) : Fin (2 ^ n) × (Fin 2 × Fin 2) ≃ Fin (2 ^ (n + 2)) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

theorem pairIndex_apply (n : Nat) (a : Fin (2 ^ n)) (t c : Fin 2) :
    pairIndex n (a, t, c) = finProdFinEquiv (finProdFinEquiv (a, t), c) := rfl

theorem tensor_pair (n : Nat) (f : Nat → Pauli) :
    opsMat (n + 2) (fun i ↦ pauliBQ (f i)) =
      Matrix.reindex (pairIndex n) (pairIndex n)
        (opsMat n (fun i ↦ pauliBQ (f (i + 2))) ⊗ₖ pair (f 0) (f 1)) := by
  ext row col
  obtain ⟨⟨a, t, c⟩, rfl⟩ := (pairIndex n).surjective row
  obtain ⟨⟨b, u, d⟩, rfl⟩ := (pairIndex n).surjective col
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [pairIndex_apply, pairIndex_apply]
  change opsMat ((n + 1) + 1) (fun i ↦ pauliBQ (f i))
    (finProdFinEquiv (finProdFinEquiv (a, t), c))
    (finProdFinEquiv (finProdFinEquiv (b, u), d)) = _
  rw [opsMat_succ_apply (n + 1) _ (finProdFinEquiv (a, t)) (finProdFinEquiv (b, u)) c d,
    opsMat_succ_apply]
  simp only [pair, Matrix.kroneckerMap_apply, pauli]
  ring

noncomputable def placed (n : Nat) (g : Step) :
    Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ :=
  Matrix.reindex (pairIndex n) (pairIndex n)
    ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ matrix g)

def letters (f : Nat → Pauli) (g : Step) (i : Nat) : Pauli :=
  let q := update (.plus, f 0, f 1) g
  if i = 0 then q.2.1 else if i = 1 then q.2.2 else f i

theorem letters_tail (f : Nat → Pauli) (g : Step) (i : Nat) :
    letters f g (i + 2) = f (i + 2) := by simp [letters]

theorem placed_conjugation (n : Nat) (g : Step) (f : Nat → Pauli) :
    placed n g * opsMat (n + 2) (fun i ↦ pauliBQ (f i)) * (placed n g)ᴴ =
      phaseScalar (update (.plus, f 0, f 1) g).1 •
        opsMat (n + 2) (fun i ↦ pauliBQ (letters f g i)) := by
  have localRule : matrix g * pair (f 0) (f 1) * (matrix g)ᴴ =
      observable (update (.plus, f 0, f 1) g) := by
    simpa only [observable, phaseScalar, one_smul] using! localLaw g (.plus, f 0, f 1)
  have lifted := EncoderConjugation.spectator _ _ _
    (opsMat n (fun i ↦ pauliBQ (f (i + 2)))) localRule
  have moved := EncoderConjugation.reindex (pairIndex n) _ _ _ lifted
  have low : letters f g 0 = (update (.plus, f 0, f 1) g).2.1 := by simp [letters]
  have high : letters f g 1 = (update (.plus, f 0, f 1) g).2.2 := by simp [letters]
  rw [tensor_pair n f, tensor_pair n (letters f g)]
  simpa only [placed, observable, letters_tail, low, high, Matrix.kronecker_smul,
    ← Matrix.reindexAlgEquiv_apply ℂ ℂ, map_smul] using! moved

theorem placed_isometry (n : Nat) (g : Step) : (placed n g)ᴴ * placed n g = 1 := by
  apply EncoderConjugation.reindex_isometry
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, matrix_isometry,
    Matrix.one_kronecker_one]

#verify_clean pairIndex_apply
#verify_clean tensor_pair
#verify_clean letters_tail
#verify_clean placed_conjugation
#verify_clean placed_isometry

end FormalRV.Compile.SignedEncoderTensor
