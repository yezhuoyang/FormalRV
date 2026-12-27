import FormalRV.Compile.CodeBlock.BlockEncodingFamily
import FormalRV.Compile.System.Protocol.SystemTensorEmbedding

/-!
# Block encoders lifted to the addressed interpreter

This module connects compositional encoders to the actual addressed signed-Pauli interpreter. `place` puts the
active block in the first `n` slots and then applies a virtual-wire permutation, and `addressed_matrix` shows
that the padding and permutation matrix is the executable ambient signed word. A checked local intertwiner
lifts to arbitrary spectator blocks, which may themselves be encoded and entangled with the active block
(`certificate`, `intertwines`, `measurement`). Only finite wire addresses are compared; no ambient matrix
equality is a certificate premise.
-/

namespace FormalRV.Compile.PlacedBlockEncoding

open BlockEncoding SignedPauliMatrix AddressedPauliMatrix SystemTensorEmbedding
open SystemTensorPermutation FormalRV.Framework.PauliSem
open scoped Kronecker

/-- Place the active block in the first n slots, then apply the virtual-wire permutation. -/
def place (n k : Nat) (σ : Equiv.Perm (Fin (n + k))) (i : Nat) : Nat :=
  if hi : i < n then (σ ⟨i, by omega⟩).val else 0

private theorem ambient_outside (width n : Nat) (placement : Nat → Nat) (p : PauliString)
    (j : Nat) (hj : j < width) (h : ∀ i, i < n → placement i ≠ j) :
    pauliAt (ambient width n placement p) j = .I := by
  have hf : (List.range n).find? (fun i ↦ placement i == j) = none := by
    apply List.find?_eq_none.mpr
    intro i hi
    simpa using! h i (List.mem_range.mp hi)
  simp [pauliAt, ambient, hj, hf]

/-- The padding/permutation matrix is exactly the executable ambient signed word. -/
theorem addressed_matrix (n k : Nat) (σ : Equiv.Perm (Fin (n + k))) (p : PauliString) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (embed n k (signedMatrix n p)) =
      signedMatrix (n + k) (ambient (n + k) n (place n k σ) p) := by
  apply scalar_opsMat_embed_reindex n k σ
    (fun i ↦ pauliBQ (pauliAt p i))
    (fun i ↦ if i < n then pauliBQ (pauliAt p i) else .I)
    (fun i ↦ pauliBQ (pauliAt (ambient (n + k) n (place n k σ) p) i))
  · intro i
    simp [i.isLt]
  · intro i
    simp [show ¬n + i.val < n by omega]
  · intro i
    by_cases hi : i.val < n
    · have hp : place n k σ i.val = (σ i).val := by simp [place, hi]
      rw [ite_eq_left hi, ← hp, ambient_at (n + k) n (place n k σ) p i.val hi]
      · simp [hp]
      · intro j hj heq
        have hh : σ ⟨j, by omega⟩ = σ i := by
          apply Fin.ext
          simpa [place, hi, hj] using! heq
        exact congrArg Fin.val (σ.injective hh)
    · rw [ite_eq_right hi, ambient_outside (n + k) n (place n k σ) p (σ i).val (σ i).isLt]
      · rfl
      · intro j hj heq
        have hh : σ ⟨j, by omega⟩ = σ i := by
          apply Fin.ext
          simpa [place, hj] using! heq
        have hv := congrArg Fin.val (σ.injective hh)
        change j = i.val at hv
        omega

variable {n k l r : Nat}

def physicalIndex (n k : Nat) (σ : Equiv.Perm (Fin (n + k))) :=
  (paddingIndex n k).trans (basisPerm σ)

/-- Spectator blocks may themselves be encoded and entangled with the active block. -/
noncomputable def certificate
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ l)))
    (d : BlockEncoding.Certificate (Fin (2 ^ k)) (Fin (2 ^ r)))
    (σ : Equiv.Perm (Fin (n + k))) :
    BlockEncoding.Certificate (Fin (2 ^ (n + k))) (Fin (2 ^ (l + r))) :=
  BlockEncoding.reindex (pair c d) (physicalIndex n k σ).symm (paddingIndex l r).symm

theorem intertwines
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ l)))
    (d : BlockEncoding.Certificate (Fin (2 ^ k)) (Fin (2 ^ r)))
    (σ : Equiv.Perm (Fin (n + k))) (p : PauliString)
    (a : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ)
    (h : signedMatrix n p * c.matrix = c.matrix * a) :
    signedMatrix (n + k) (ambient (n + k) n (place n k σ) p) *
        (certificate c d σ).matrix = (certificate c d σ).matrix * embed l r a := by
  have ht := pair_intertwines c.matrix d.matrix (signedMatrix n p)
    (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) a
    (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ) h (by simp)
  have hr := reindex_intertwines _ _ _ ht (physicalIndex n k σ).symm (paddingIndex l r).symm
  rw [← addressed_matrix n k σ p]
  simpa only [certificate, BlockEncoding.reindex, pair, embed, Matrix.reindexAlgEquiv_apply,
    Matrix.reindex_apply, Matrix.submatrix_submatrix, physicalIndex,
    Equiv.coe_trans, Function.comp_def] using! hr

theorem measurement
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ l)))
    (d : BlockEncoding.Certificate (Fin (2 ^ k)) (Fin (2 ^ r)))
    (σ : Equiv.Perm (Fin (n + k))) (p : PauliString)
    (a : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ)
    (h : signedMatrix n p * c.matrix = c.matrix * a)
    (b : Bool) (ρ : Matrix (Fin (2 ^ (l + r))) (Fin (2 ^ (l + r))) ℂ) :
    FormalRV.PauliRotation.projHalf
        (signedMatrix (n + k) (ambient (n + k) n (place n k σ) p)) b *
        EncodingIsometry.encodeDensity (certificate c d σ).matrix ρ *
        (FormalRV.PauliRotation.projHalf
          (signedMatrix (n + k) (ambient (n + k) n (place n k σ) p)) b).conjTranspose =
      EncodingIsometry.encodeDensity (certificate c d σ).matrix
        (FormalRV.PauliRotation.projHalf (embed l r a) b * ρ *
          (FormalRV.PauliRotation.projHalf (embed l r a) b).conjTranspose) :=
  EncodingIsometry.measurement_transport _ _ _ (intertwines c d σ p a h) b ρ

#verify_clean addressed_matrix
#verify_clean certificate
#verify_clean intertwines
#verify_clean measurement

end FormalRV.Compile.PlacedBlockEncoding
