import FormalRV.Compile.Register.Block.BlockRegisterOperators
import FormalRV.Compile.Register.PlacedBlockEncoding

/-!
# Padding and permuting an addressed Pauli

Padding and permuting an already addressed Pauli equals direct interpretation at the new addresses
(`addressed_matrix`, `padded_intertwines`, `signed_cast`). All phases and identity positions are retained. No
matrix equality is assumed.
-/

namespace FormalRV.Compile.AddressedTensorTransport

open AddressedPauliMatrix SignedPauliMatrix SystemTensorEmbedding SystemTensorPermutation
open BlockRegisterOperators

theorem addressed_matrix (width extra n : Nat) (source target : Nat → Nat)
    (bounded : ∀ i, i < n → source i < width)
    (injective : ∀ i, i < n → ∀ j, j < n → source i = source j → i = j)
    (σ : Equiv.Perm (Fin (width + extra)))
    (matching : ∀ i : Fin n, target i.val =
      (σ ((⟨source i.val, bounded _ i.isLt⟩ : Fin width).castAdd extra)).val)
    (p : FormalRV.Framework.PauliSem.PauliString) :
    Matrix.reindex (basisPerm σ) (basisPerm σ)
        (embed width extra (signedMatrix width (ambient width n source p))) =
      signedMatrix (width + extra) (ambient (width + extra) n target p) := by
  have targetBound (i : Fin n) : target i.val < width + extra := by
    rw [matching i]
    exact (σ _).isLt
  have targetInj (i : Fin n) (j : Nat) (hj : j < n) (he : target j = target i.val) : j = i.val := by
    rw [matching ⟨j, hj⟩, matching i] at he
    have hs := congrArg Fin.val (σ.injective (Fin.ext he))
    exact injective j hj i.val i.isLt hs
  apply scalar_opsMat_embed_reindex width extra σ
    (fun i ↦ pauliBQ (pauliAt (ambient width n source p) i))
    (fun i ↦ if i < width then pauliBQ (pauliAt (ambient width n source p) i) else .I)
    (fun i ↦ pauliBQ (pauliAt (ambient (width + extra) n target p) i))
  · intro i
    simp [i.isLt]
  · intro i
    simp [show ¬width + i.val < width by omega]
  · intro i
    by_cases hit : ∃ j : Fin n,
      ((⟨source j.val, bounded _ j.isLt⟩ : Fin width).castAdd extra) = i
    · obtain ⟨j, rfl⟩ := hit
      simp only [Fin.val_castAdd]
      rw [ite_eq_left (bounded _ j.isLt), ← matching j]
      rw [ambient_at (width + extra) n target p j.val j.isLt (targetBound j) (targetInj j)]
      rw [ambient_at width n source p j.val j.isLt (bounded _ j.isLt)]
      exact fun q hq he ↦ injective q hq j.val j.isLt he
    · have ha : ∀ j, j < n → target j ≠ (σ i).val := by
        intro j hj he
        rw [matching ⟨j, hj⟩] at he
        exact hit ⟨⟨j, hj⟩, σ.injective (Fin.ext he)⟩
      rw [ambient_absent (width + extra) n target p (σ i) ha]
      by_cases hi : i.val < width
      · rw [ite_eq_left hi]
        have hb : ∀ j, j < n → source j ≠ i.val := by
          intro j hj he
          exact hit ⟨⟨j, hj⟩, Fin.ext he⟩
        rw [ambient_absent width n source p ⟨i.val, hi⟩ hb]
      · rw [ite_eq_right hi]
        rfl

open BlockEncoding BlockRegister
open scoped Kronecker

theorem padded_intertwines
    (c : BlockEncoding.Certificate (Fin (2 ^ n)) (Fin (2 ^ l)))
    (d : BlockEncoding.Certificate (Fin (2 ^ k)) (Fin (2 ^ r)))
    (σ : Equiv.Perm (Fin (n + k)))
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (a : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ)
    (h : A * c.matrix = c.matrix * a) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (embed n k A) *
        (PlacedBlockEncoding.certificate c d σ).matrix =
      (PlacedBlockEncoding.certificate c d σ).matrix * embed l r a := by
  have ht := pair_intertwines c.matrix d.matrix A (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    a (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℂ) h (by simp)
  have hr := reindex_intertwines _ _ _ ht
    (PlacedBlockEncoding.physicalIndex n k σ).symm (paddingIndex l r).symm
  simpa only [PlacedBlockEncoding.certificate, BlockEncoding.reindex, pair, embed,
    Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_submatrix,
    PlacedBlockEncoding.physicalIndex, Equiv.coe_trans, Function.comp_def] using! hr

theorem signed_cast {left right : Nat} (h : left = right) (n : Nat) (place : Nat → Nat)
    (p : FormalRV.Framework.PauliSem.PauliString) :
    (signedMatrix left (ambient left n place p)).submatrix
        (finCongr (congrArg (2 ^ ·) h)).symm (finCongr (congrArg (2 ^ ·) h)).symm =
      signedMatrix right (ambient right n place p) := by
  subst right
  rfl

#verify_clean addressed_matrix
#verify_clean padded_intertwines
#verify_clean signed_cast

end FormalRV.Compile.AddressedTensorTransport
