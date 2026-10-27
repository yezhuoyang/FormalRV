import FormalRV.Compile.Passes.Register.RegisterCat

/-!
# Zero-padding the unused logical qubits of a family

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §3.6 (the padded form) and
`docs/design/YOKED_COLD_STORAGE_PROPOSAL.md` §5 (the cold register: 1280 logicals in
`[[256, 194, 4]]` blocks, 7 blocks = 1358 logical slots).

A family of `c` blocks of a code with `k` logicals per block has `k·c` logical slots; a program
uses the first `used ≤ k·c`.  The unused slots are in the state `|0⟩`:

* `PK kc used` is the isometry `Fin (2^used) → Fin (2^kc)` that sets the high `kc − used` bits to
  `0` (entry `1` where the two indices are equal);
* `PK_isometry`: `PKᴴ PK = 1`;
* `PK_axis`: a single-wire Pauli on a used wire `q < used` commutes with the padding,
  `axisMat kc [q] · PK = PK · axisMat used [q]`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix
open scoped Kronecker
open FormalRV.Compile.SystemTensorEmbedding
open FormalRV.PauliRotation

/-- Set the high `kc − used` bits to `0`. -/
noncomputable def PK (kc used : Nat) : Matrix (Fin (2 ^ kc)) (Fin (2 ^ used)) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- The ket `|0…0⟩` of `d` bits, as a column on zero bits. -/
noncomputable def ket0 (d : Nat) : Matrix (Fin (2 ^ d)) (Fin (2 ^ 0)) ℂ :=
  Matrix.of fun a _ ↦ if a.val = 0 then 1 else 0

theorem opCat_one {n m : Nat} :
    opCat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) =
      1 := by
  unfold opCat
  rw [Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

theorem opCat_conjTranspose {n₁ n₂ m₁ m₂ : Nat} (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ) :
    (opCat A B).conjTranspose = opCat A.conjTranspose B.conjTranspose := by
  unfold opCat
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]

theorem ket0_gram (d : Nat) :
    (ket0 d).conjTranspose * ket0 d = (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) := by
  ext i j
  have hij : i = j := Fin.ext (by
    have h1 := i.isLt
    have h2 := j.isLt
    simp only [Nat.pow_zero] at h1 h2
    omega)
  subst hij
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ket0, Matrix.of_apply,
    Matrix.one_apply_eq]
  rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d))]
  · simp
  · intro a _ ha
    have : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem PK_eq (used d : Nat) :
    PK (used + d) used = opCat (1 : Matrix (Fin (2 ^ used)) (Fin (2 ^ used)) ℂ) (ket0 d) := by
  ext i j
  obtain ⟨⟨a, c⟩, rfl⟩ := (paddingIndex used d).surjective i
  have hj : (paddingIndex used 0).symm j = (j, 0) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [paddingIndex_val]
    simp
  have hk : (opCat (1 : Matrix (Fin (2 ^ used)) (Fin (2 ^ used)) ℂ) (ket0 d))
      (paddingIndex used d (a, c)) j = (1 : Matrix (Fin (2 ^ used)) (Fin (2 ^ used)) ℂ) a j *
        ket0 d c 0 := by
    simp only [opCat, Matrix.submatrix_apply, Equiv.symm_apply_apply, hj]
    rfl
  rw [hk]
  simp only [PK, Matrix.of_apply, ket0, paddingIndex_val, Matrix.one_apply]
  by_cases hc : c.val = 0
  · simp [hc, Fin.ext_iff]
  · have hP : 2 ^ used ≤ 2 ^ used * c.val := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc)
    have hj' := j.isLt
    have : a.val + 2 ^ used * c.val ≠ j.val := by omega
    simp [hc, this]

theorem PK_isometry (kc used : Nat) (h : used ≤ kc) :
    (PK kc used).conjTranspose * PK kc used = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [PK_eq, opCat_conjTranspose, opCat_mul, Matrix.conjTranspose_one, Matrix.one_mul, ket0_gram]
  exact opCat_one

theorem PK_axis (kc used : Nat) (h : used ≤ kc) (q : Nat) (kind : FormalRV.PPM.Prog.PKind)
    (hq : q < used) :
    axisMat kc [⟨q, kind⟩] * PK kc used = PK kc used * axisMat used [⟨q, kind⟩] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : axisMat used [(⟨q, kind⟩ : FormalRV.PPM.Prog.PFactor)] =
      opCat (axisMat used [(⟨q, kind⟩ : FormalRV.PPM.Prog.PFactor)])
        (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) := (axis_left used 0 q kind hq).symm
  rw [PK_eq]
  conv_lhs => rw [← axis_left used d q kind hq]
  conv_rhs => rw [e]
  rw [opCat_mul, opCat_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.PK_isometry
#verify_clean FormalRV.Compile.Passes.LayoutM.PK_axis
#verify_clean FormalRV.Compile.Passes.LayoutM.opCat_one
#verify_clean FormalRV.Compile.Passes.LayoutM.opCat_conjTranspose
