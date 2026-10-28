import FormalRV.Compile.System.Protocol.SystemTensorPermutation
import FormalRV.Compile.System.Protocol.SystemPhasePrimitive

/-!
# Identity spectators for little-endian Pauli and primitive matrices

This module adds identity spectators to the existing little-endian Pauli and primitive matrices.
Padding (`embed`, over `paddingIndex`) is the ordinary tensor product with an identity, reindexed with
the original wires first; it preserves products, adjoints and complex scalars exactly (`embed_one`,
`embed_add`, `embed_smul`, `embed_sub`, `embed_mul`, `embed_adjoint`, `embed_list_prod`). A supplied
wire permutation can then move a private check wire to its distinct arena address (`opsMat_embed`,
`scalar_opsMat_embed_reindex`, `axisMat_embed`, `controlledMatrix_embed`, `phaseMatrix_embed`, and
their `_reindex` forms).

## Scope

These are operator identities, without assumptions that spectator states are unentangled. They
introduce neither gate execution nor a resource model. Extending an arbitrary injection to a
permutation, and relating a full scheduled program to these matrices, remain separate.
-/

namespace FormalRV.Compile.SystemTensorEmbedding

open Matrix FormalRV.PauliRotation FormalRV.BQCode FormalRV.PPM.Prog
open SystemTensorPermutation SystemPhasePrimitive
open scoped BigOperators Kronecker

/-- Original wires are low bits; the identity spectators occupy the high bits. -/
def paddingIndex (n k : Nat) : Fin (2 ^ n) × Fin (2 ^ k) ≃ Fin (2 ^ (n + k)) :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans
    (finCongr (by simp [pow_add, Nat.mul_comm]))

theorem paddingIndex_val (n k : Nat) (i : Fin (2 ^ n)) (a : Fin (2 ^ k)) :
    (paddingIndex n k (i, a) : Nat) = (i : Nat) + 2 ^ n * (a : Nat) := by
  simp [paddingIndex, finProdFinEquiv_apply_val]

/-- Concatenating wire bits gives exactly the same original/spectator coordinates. -/
theorem encode_append (n k : Nat) (a : Fin n → Fin 2) (b : Fin k → Fin 2) :
    finFunctionFinEquiv (Fin.append a b) =
      paddingIndex n k (finFunctionFinEquiv a, finFunctionFinEquiv b) := by
  apply Fin.ext
  simp only [finFunctionFinEquiv_apply, paddingIndex_val, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The usual operator tensor identity, expressed in the existing basis convention. -/
noncomputable def embed (n k : Nat) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + k))) (Fin (2 ^ (n + k))) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (paddingIndex n k) (A ⊗ₖ (1 : Matrix _ _ ℂ))

variable {n k : Nat} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

theorem embed_apply (i j : Fin (2 ^ n)) (a b : Fin (2 ^ k)) :
    embed n k A (paddingIndex n k (i, a)) (paddingIndex n k (j, b)) =
      A i j * (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) a b := by
  simp [embed, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]

theorem embed_one : embed n k (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := by
  simp only [embed, Matrix.one_kronecker_one, map_one]

theorem embed_add : embed n k (A + B) = embed n k A + embed n k B := by
  simp only [embed, Matrix.add_kronecker, map_add]

theorem embed_smul (scalar : ℂ) : embed n k (scalar • A) = scalar • embed n k A := by
  simp only [embed, Matrix.smul_kronecker, map_smul]

theorem embed_sub : embed n k (A - B) = embed n k A - embed n k B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, embed_add, embed_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- In particular, padding a chronological matrix product preserves its exact order. -/
theorem embed_mul : embed n k (A * B) = embed n k A * embed n k B := by
  unfold embed
  rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem embed_adjoint : embed n k Aᴴ = (embed n k A)ᴴ := by
  simp only [embed, Matrix.reindexAlgEquiv_apply, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem embed_list_prod (word : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) :
    embed n k word.prod = (word.map (embed n k)).prod := by
  induction word with
  | nil => exact embed_one
  | cons a rest ih => simp only [List.prod_cons, List.map_cons, embed_mul, ih]

/-- A finite Pauli prefix is unchanged and every additional wire is exactly identity. -/
theorem opsMat_embed (n k : Nat) (f g : Nat → Pauli)
    (original : ∀ i : Fin n, g i.val = f i.val)
    (spectators : ∀ i : Fin k, g (n + i.val) = .I) :
    embed n k (opsMat n f) = opsMat (n + k) g := by
  ext row col
  obtain ⟨⟨i, a⟩, rfl⟩ := (paddingIndex n k).surjective row
  obtain ⟨⟨j, b⟩, rfl⟩ := (paddingIndex n k).surjective col
  obtain ⟨i, rfl⟩ := finFunctionFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finFunctionFinEquiv.surjective j
  obtain ⟨a, rfl⟩ := finFunctionFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finFunctionFinEquiv.surjective b
  rw [embed_apply, ← encode_append, ← encode_append, opsMat_basis_product,
    opsMat_basis_product, Fin.prod_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right,
    original, spectators]
  rw [← opsMat_basis_product k (fun _ ↦ .I) a b, opsMat_one]

theorem scalar_opsMat_embed (n k : Nat) (f g : Nat → Pauli)
    (original : ∀ i : Fin n, g i.val = f i.val)
    (spectators : ∀ i : Fin k, g (n + i.val) = .I) (scalar : ℂ) :
    embed n k (scalar • opsMat n f) = scalar • opsMat (n + k) g := by
  rw [embed_smul, opsMat_embed n k f g original spectators]

/-- Padding followed by a supplied permutation preserves the entire signed operator. -/
theorem scalar_opsMat_embed_reindex (n k : Nat) (σ : Equiv.Perm (Fin (n + k)))
    (f g h : Nat → Pauli) (original : ∀ i : Fin n, g i.val = f i.val)
    (spectators : ∀ i : Fin k, g (n + i.val) = .I)
    (matching : ∀ i : Fin (n + k), h (σ i).val = g i.val) (scalar : ℂ) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (embed n k (scalar • opsMat n f)) =
      scalar • opsMat (n + k) h := by
  rw [scalar_opsMat_embed n k f g original spectators scalar]
  exact scalar_opsMat_reindex σ g h matching scalar

/-- A bounded single-wire axis acts identically after adjoining identity spectators. -/
theorem axisMat_embed (n k q : Nat) (kind : PKind) (hq : q < n) :
    embed n k (axisMat n [⟨q, kind⟩]) = axisMat (n + k) [⟨q, kind⟩] := by
  apply opsMat_embed
  · intro i
    rfl
  · intro i
    have hne : q ≠ n + i.val := by omega
    simp [kindFn, hne]

/-- Both independently addressed controlled-gate operands survive padding unchanged. -/
theorem controlledMatrix_embed (n k c t : Nat) (kind : PKind) (hct : c ≠ t)
    (hc : c < n) (ht : t < n) :
    embed n k (controlledMatrix n c t kind) = controlledMatrix (n + k) c t kind := by
  rw [controlledMatrix_projector n c t kind hct hc,
    controlledMatrix_projector (n + k) c t kind hct (by omega)]
  simp only [embed_smul, embed_sub, embed_add, embed_mul, embed_one,
    axisMat_embed n k c .z hc, axisMat_embed n k t kind ht]

theorem phaseMatrix_embed (n k c : Nat) (hc : c < n) :
    embed n k (phaseMatrix n c) = phaseMatrix (n + k) c := by
  rw [phaseMatrix_eq_axis, phaseMatrix_eq_axis, axisMat_embed n k c .z hc]

/-- A singleton axis follows its exact wire, with every other coordinate still identity. -/
theorem axisMat_reindex {width : Nat} (σ : Equiv.Perm (Fin width))
    (q : Fin width) (kind : PKind) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (axisMat width [⟨q.val, kind⟩]) =
      axisMat width [⟨(σ q).val, kind⟩] := by
  apply opsMat_reindex
  intro i
  by_cases hi : i = q
  · subst i
    simp [kindFn]
  · have hp : q.val ≠ i.val := fun h ↦ hi (Fin.ext h).symm
    have hs : (σ q).val ≠ (σ i).val := fun h ↦ hi (σ.injective (Fin.ext h)).symm
    simp [kindFn, hp, hs]

/-- Relabelling changes control and target together, preserving the normalized complex phase. -/
theorem controlledMatrix_reindex {width : Nat} (σ : Equiv.Perm (Fin width))
    (c t : Fin width) (kind : PKind) (hct : c ≠ t) :
    Matrix.reindex (basisPerm σ) (basisPerm σ)
        (controlledMatrix width c.val t.val kind) =
      controlledMatrix width (σ c).val (σ t).val kind := by
  rw [controlledMatrix_projector width c.val t.val kind
      (fun h ↦ hct (Fin.ext h)) c.isLt,
    controlledMatrix_projector width (σ c).val (σ t).val kind
      (fun h ↦ hct (σ.injective (Fin.ext h))) (σ c).isLt]
  change Matrix.reindexAlgEquiv ℂ ℂ (basisPerm σ) _ = _
  simp only [map_smul, map_sub, map_add, map_mul, map_one, Matrix.reindexAlgEquiv_apply,
    axisMat_reindex]

theorem phaseMatrix_reindex {width : Nat} (σ : Equiv.Perm (Fin width)) (c : Fin width) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (phaseMatrix width c.val) =
      phaseMatrix width (σ c).val := by
  rw [phaseMatrix_eq_axis, phaseMatrix_eq_axis, axisMat_reindex]

/-- Direct local-to-arena controlled primitive, for any supplied permutation of the padded wires. -/
theorem controlledMatrix_embed_reindex (n k : Nat) (σ : Equiv.Perm (Fin (n + k)))
    (c t : Fin n) (kind : PKind) (hct : c ≠ t) :
    Matrix.reindex (basisPerm σ) (basisPerm σ)
        (embed n k (controlledMatrix n c.val t.val kind)) =
      controlledMatrix (n + k) (σ (c.castAdd k)).val (σ (t.castAdd k)).val kind := by
  rw [controlledMatrix_embed n k c.val t.val kind (fun h ↦ hct (Fin.ext h)) c.isLt t.isLt]
  exact controlledMatrix_reindex σ (c.castAdd k) (t.castAdd k) kind
    (fun h ↦ hct (Fin.ext (congrArg (fun i : Fin (n + k) ↦ i.val) h)))

theorem phaseMatrix_embed_reindex (n k : Nat) (σ : Equiv.Perm (Fin (n + k)))
    (c : Fin n) :
    Matrix.reindex (basisPerm σ) (basisPerm σ) (embed n k (phaseMatrix n c.val)) =
      phaseMatrix (n + k) (σ (c.castAdd k)).val := by
  rw [phaseMatrix_embed n k c.val c.isLt]
  exact phaseMatrix_reindex σ (c.castAdd k)

#verify_clean paddingIndex_val
#verify_clean encode_append
#verify_clean embed_apply
#verify_clean embed_one
#verify_clean embed_add
#verify_clean embed_smul
#verify_clean embed_sub
#verify_clean embed_mul
#verify_clean embed_adjoint
#verify_clean embed_list_prod
#verify_clean opsMat_embed
#verify_clean scalar_opsMat_embed
#verify_clean scalar_opsMat_embed_reindex
#verify_clean axisMat_embed
#verify_clean controlledMatrix_embed
#verify_clean phaseMatrix_embed
#verify_clean axisMat_reindex
#verify_clean controlledMatrix_reindex
#verify_clean phaseMatrix_reindex
#verify_clean controlledMatrix_embed_reindex
#verify_clean phaseMatrix_embed_reindex

end FormalRV.Compile.SystemTensorEmbedding
