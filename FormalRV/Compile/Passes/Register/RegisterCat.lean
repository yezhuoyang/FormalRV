import FormalRV.Compile.Passes.Encoding.EncodingInstance
import FormalRV.Compile.Register.Block.BlockRegisterChecks
import FormalRV.Compile.Register.Block.BlockRegisterOperators
import FormalRV.Verifier.ProofGate

/-!
# Registers of blocks of different codes: concatenation

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §3.6.

`BlockRegister` lays out `count` blocks of ONE code, block `i` on bits `[n·i, n·(i+1))`.  A
layout with several families needs the blocks of several codes next to each other.  Two
registers concatenate by `paddingIndex` (the first one on the low bits): `opCat A B` is
`A ⊗ B` as an operator on `n₁ + n₂` bits, `catCert` the tensor product of two block
certificates through it.  The operators of one part, placed on its bits, are the operators
`opCat A 1` and `opCat 1 B`; for a Pauli string placed by `ambient` they are the `ambient` of the
same string on the wider register (`signed_left`, `signed_right`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix
open scoped Kronecker
open FormalRV.Compile.SystemTensorEmbedding
open FormalRV.PauliRotation
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Compile.AddressedPauliMatrix
open FormalRV.Framework.PauliSem (PauliString)

/-! ## §1. The tensor product of two operators on bits -/

/-- `A ⊗ B` on `n₁ + n₂` bits (the first operand on the low bits). -/
noncomputable def opCat {n₁ n₂ m₁ m₂ : Nat} (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ) :
    Matrix (Fin (2 ^ (n₁ + n₂))) (Fin (2 ^ (m₁ + m₂))) ℂ :=
  (A ⊗ₖ B).submatrix (paddingIndex n₁ n₂).symm (paddingIndex m₁ m₂).symm

theorem opCat_mul {n₁ n₂ m₁ m₂ l₁ l₂ : Nat} (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ) (C : Matrix (Fin (2 ^ m₁)) (Fin (2 ^ l₁)) ℂ)
    (D : Matrix (Fin (2 ^ m₂)) (Fin (2 ^ l₂)) ℂ) :
    opCat A B * opCat C D = opCat (A * C) (B * D) := by
  unfold opCat
  rw [Matrix.submatrix_mul_equiv _ _ _ (paddingIndex m₁ m₂).symm, ← Matrix.mul_kronecker_mul]

theorem opCat_smul {n₁ n₂ m₁ m₂ : Nat} (c : ℂ) (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ) : opCat (c • A) B = c • opCat A B := by
  unfold opCat
  rw [Matrix.smul_kronecker]
  ext i j
  simp

theorem embed_eq_opCat (n k : Nat) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    embed n k A = opCat A (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
  simp [embed, opCat, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]

/-- The tensor of the Pauli operators of two parts is the Pauli operator of the whole. -/
theorem opsMat_cat (n k : Nat) (g : Nat → FormalRV.BQCode.Pauli) :
    opCat (opsMat n g) (opsMat k (fun i ↦ g (n + i))) = opsMat (n + k) g := by
  ext row col
  obtain ⟨⟨i, a⟩, rfl⟩ := (paddingIndex n k).surjective row
  obtain ⟨⟨j, b⟩, rfl⟩ := (paddingIndex n k).surjective col
  obtain ⟨i, rfl⟩ := finFunctionFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finFunctionFinEquiv.surjective j
  obtain ⟨a, rfl⟩ := finFunctionFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finFunctionFinEquiv.surjective b
  simp only [opCat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply]
  rw [← encode_append, ← encode_append, SystemTensorPermutation.opsMat_basis_product,
    SystemTensorPermutation.opsMat_basis_product, SystemTensorPermutation.opsMat_basis_product,
    Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]

/-! ## §2. Placing a Pauli string on the left or the right part -/

theorem pauliAt_ambient (W m : Nat) (pl : Nat → Nat) (p : PauliString) (j : Nat) :
    pauliAt (ambient W m pl p) j =
      if j < W then
        (match (List.range m).find? (fun i ↦ pl i == j) with
          | some i => pauliAt p i
          | none => .I)
      else .I := by
  by_cases hj : j < W
  · simp only [pauliAt, ambient, hj, if_true, List.getElem?_map, List.getElem?_range,
      Option.map_some, Option.getD_some]
    rfl
  · simp [pauliAt, ambient, hj]

theorem opCat_smul_right {n₁ n₂ m₁ m₂ : Nat} (c : ℂ) (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ) : opCat A (c • B) = c • opCat A B := by
  unfold opCat
  rw [Matrix.kronecker_smul]
  ext i j
  simp

/-- A string placed on the low `n₁` bits, then on `n₁ + n₂` bits: the tensor with the identity. -/
theorem signed_left (n₁ n₂ m : Nat) (pl : Nat → Nat) (p : PauliString)
    (hpl : ∀ x, x < m → pl x < n₁) :
    signedMatrix (n₁ + n₂) (ambient (n₁ + n₂) m pl p) =
      opCat (signedMatrix n₁ (ambient n₁ m pl p)) (1 : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) := by
  unfold signedMatrix
  rw [opCat_smul, ambient_phase, ambient_phase]
  congr 1
  rw [← opsMat_cat]
  have e1 : opsMat n₁ (fun i ↦ pauliBQ (pauliAt (ambient (n₁ + n₂) m pl p) i)) =
      opsMat n₁ (fun i ↦ pauliBQ (pauliAt (ambient n₁ m pl p) i)) := by
    apply SystemSurgeryTensor.opsMat_congr
    intro i hi
    rw [pauliAt_ambient, pauliAt_ambient, if_pos (by omega), if_pos hi]
  have e2 : opsMat n₂ (fun i ↦ pauliBQ (pauliAt (ambient (n₁ + n₂) m pl p) (n₁ + i))) =
      (1 : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ n₂)) ℂ) := by
    rw [← opsMat_one n₂]
    apply SystemSurgeryTensor.opsMat_congr
    intro i hi
    have hn : (List.range m).find? (fun x ↦ pl x == n₁ + i) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      have := hpl x (List.mem_range.mp hx)
      simp only [beq_iff_eq]
      omega
    rw [pauliAt_ambient, hn]
    split <;> rfl
  rw [e1, e2]

/-- …and on the high `n₂` bits: the identity tensored with the string. -/
theorem signed_right (n₁ n₂ m : Nat) (pl : Nat → Nat) (p : PauliString)
    (_hpl : ∀ x, x < m → pl x < n₂) :
    signedMatrix (n₁ + n₂) (ambient (n₁ + n₂) m (fun x ↦ n₁ + pl x) p) =
      opCat (1 : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) (signedMatrix n₂ (ambient n₂ m pl p)) := by
  unfold signedMatrix
  rw [opCat_smul_right, ambient_phase, ambient_phase]
  congr 1
  rw [← opsMat_cat]
  have e1 : opsMat n₁ (fun i ↦ pauliBQ (pauliAt (ambient (n₁ + n₂) m (fun x ↦ n₁ + pl x) p) i)) =
      (1 : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ n₁)) ℂ) := by
    rw [← opsMat_one n₁]
    apply SystemSurgeryTensor.opsMat_congr
    intro i hi
    have hn : (List.range m).find? (fun x ↦ n₁ + pl x == i) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      simp only [beq_iff_eq]
      omega
    rw [pauliAt_ambient, hn]
    split <;> rfl
  have e2 : opsMat n₂ (fun i ↦ pauliBQ (pauliAt (ambient (n₁ + n₂) m (fun x ↦ n₁ + pl x) p)
        (n₁ + i))) = opsMat n₂ (fun i ↦ pauliBQ (pauliAt (ambient n₂ m pl p) i)) := by
    apply SystemSurgeryTensor.opsMat_congr
    intro i hi
    have hf : (fun x ↦ n₁ + pl x == n₁ + i) = (fun x ↦ pl x == i) := by
      funext x
      by_cases h : pl x = i <;> simp [h]
    rw [pauliAt_ambient, pauliAt_ambient, if_pos (by omega), if_pos hi, hf]
  rw [e1, e2]

/-- A single-bit axis on the low part. -/
theorem axis_left (k₁ k₂ q : Nat) (kind : FormalRV.PPM.Prog.PKind) (hq : q < k₁) :
    opCat (axisMat k₁ [⟨q, kind⟩]) (1 : Matrix (Fin (2 ^ k₂)) (Fin (2 ^ k₂)) ℂ) =
      axisMat (k₁ + k₂) [⟨q, kind⟩] := by
  rw [← embed_eq_opCat]
  exact axisMat_embed k₁ k₂ q kind hq

/-- …and on the high part. -/
theorem axis_right (k₁ k₂ q : Nat) (kind : FormalRV.PPM.Prog.PKind) :
    opCat (1 : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ) (axisMat k₂ [⟨q, kind⟩]) =
      axisMat (k₁ + k₂) [⟨k₁ + q, kind⟩] := by
  unfold axisMat
  rw [← opsMat_cat]
  have e1 : opsMat k₁ (kindFn [(⟨k₁ + q, kind⟩ : FormalRV.PPM.Prog.PFactor)]) =
      (1 : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ) := by
    rw [← opsMat_one k₁]
    apply SystemSurgeryTensor.opsMat_congr
    intro i hi
    rw [kindFn_single, if_neg (by omega)]
  have e2 : opsMat k₂ (fun i ↦ kindFn [(⟨k₁ + q, kind⟩ : FormalRV.PPM.Prog.PFactor)] (k₁ + i)) =
      opsMat k₂ (kindFn [(⟨q, kind⟩ : FormalRV.PPM.Prog.PFactor)]) := by
    apply SystemSurgeryTensor.opsMat_congr
    intro i hi
    rw [kindFn_single, kindFn_single]
    by_cases h : q = i
    · subst h; simp
    · rw [if_neg h, if_neg (by omega)]
  rw [e1, e2]

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.opsMat_cat
#verify_clean FormalRV.Compile.Passes.LayoutM.signed_left
#verify_clean FormalRV.Compile.Passes.LayoutM.signed_right
#verify_clean FormalRV.Compile.Passes.LayoutM.axis_left
#verify_clean FormalRV.Compile.Passes.LayoutM.axis_right
