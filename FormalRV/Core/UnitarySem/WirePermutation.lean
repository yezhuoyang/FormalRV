import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge
import FormalRV.Core.PadAction.CCXToffoliComplete
import FormalRV.Core.UnitaryOps
import FormalRV.Verifier.ProofGate

/-!
# Wire permutations of the padded gates

A permutation `σ` of the `dim` wires moves the bit of wire `q` to wire `σ q` (`wireMove`). Its
basis permutation `permOp σ` sends `f_to_vec dim g` to `f_to_vec dim (wireMove σ g)`
(`permOp_f_to_vec`); it is unitary, its adjoint the inverse permutation's
(`permOp_conjTranspose`, `permOp_symm_mul`). Conjugation by it moves a padded gate from wire `n` to
wire `σ n`, for every `2 × 2` matrix (`permOp_pad_u`), so it moves a controlled gate
(`permOp_pad_ctrl`) and a measurement projector (`permOp_proj`) the same way. The wires beyond
`dim` stay where they are (`permWire`).

`pad_u_f_to_vec` is the basis action of `pad_u` for any `2 × 2` matrix, of which the Hadamard and
Pauli cases of `PadActionGateEntry` are instances.
-/

set_option autoImplicit false

namespace FormalRV.Framework

open Matrix

/-! ## A padded gate on a basis state, for any `2 × 2` matrix -/

theorem pad_u_on_basis_vector_padEquiv {dim n : Nat} (h : n < dim)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (kH : Fin (2 ^ n)) (kM : Fin 2) (kL : Fin (2 ^ (dim - n - 1))) :
    pad_u dim n M * basis_vector (2 ^ dim) (padEquiv dim n h ((kH, kM), kL)).val =
      M 0 kM • basis_vector (2 ^ dim) (padEquiv dim n h ((kH, (0 : Fin 2)), kL)).val +
        M 1 kM • basis_vector (2 ^ dim) (padEquiv dim n h ((kH, (1 : Fin 2)), kL)).val := by
  ext r jj
  have hj : jj = 0 := Subsingleton.elim _ _
  subst hj
  obtain ⟨⟨⟨rH, rM⟩, rL⟩, hr⟩ : ∃ x, padEquiv dim n h x = r :=
    ⟨(padEquiv dim n h).symm r, (padEquiv dim n h).apply_symm_apply r⟩
  rw [← hr, pad_u_basis_vector_entry h M kH kM kL rH rM rL]
  simp only [Matrix.add_apply, Matrix.smul_apply, basis_vector_apply, smul_eq_mul]
  have h_iff_0 : (padEquiv dim n h ((rH, rM), rL)).val =
      (padEquiv dim n h ((kH, (0 : Fin 2)), kL)).val ↔ (rH = kH ∧ rM = (0 : Fin 2) ∧ rL = kL) := by
    rw [padEquiv_val_eq_iff]; simp [Prod.mk.injEq, and_assoc]
  have h_iff_1 : (padEquiv dim n h ((rH, rM), rL)).val =
      (padEquiv dim n h ((kH, (1 : Fin 2)), kL)).val ↔ (rH = kH ∧ rM = (1 : Fin 2) ∧ rL = kL) := by
    rw [padEquiv_val_eq_iff]; simp [Prod.mk.injEq, and_assoc]
  simp only [h_iff_0, h_iff_1]
  by_cases h1 : rH = kH
  · by_cases h3 : rL = kL
    · subst h1; subst h3
      fin_cases rM <;> simp
    · simp [h1, h3]
  · simp [h1]

/-- ★ **A padded gate on a basis state**: the wire's bit `b` goes to `0` and `1` with the
matrix's column `b`. -/
theorem pad_u_f_to_vec (dim n : Nat) (h : n < dim) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (g : Nat → Bool) :
    pad_u dim n M * f_to_vec dim g =
      M 0 ⟨if g n then 1 else 0, by split_ifs <;> omega⟩ • f_to_vec dim (update g n false) +
        M 1 ⟨if g n then 1 else 0, by split_ifs <;> omega⟩ • f_to_vec dim (update g n true) := by
  rw [f_to_vec_eq_basis_padEquiv dim n h g, pad_u_on_basis_vector_padEquiv h,
    ← f_to_vec_update_false_eq_padEquiv dim n h g, ← f_to_vec_update_true_eq_padEquiv dim n h g]

/-! ## Basis states and their indices -/

theorem f_to_vec_congr (dim : Nat) (f g : Nat → Bool) (h : ∀ i, i < dim → f i = g i) :
    f_to_vec dim f = f_to_vec dim g := by
  unfold f_to_vec
  rw [funbool_to_nat_congr dim f g h]

/-- The bits of a basis index read back. -/
theorem nat_to_funbool_funbool : ∀ (dim : Nat) (g : Nat → Bool) (i : Nat), i < dim →
    nat_to_funbool dim (funbool_to_nat dim g) i = g i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, g, i, hi => by
      unfold nat_to_funbool
      rw [funbool_to_nat_succ]
      by_cases hik : i = k
      · subst hik
        rw [show i + 1 - 1 - i = 0 by omega, pow_zero, Nat.div_one]
        cases g i <;> simp [Nat.add_mod]
      · have ih := nat_to_funbool_funbool k g i (by omega)
        unfold nat_to_funbool at ih
        rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
          show (2 * funbool_to_nat k g + (if g k = true then 1 else 0)) / 2 = funbool_to_nat k g by
            split_ifs <;> omega]
        exact ih

/-- Every basis vector is a basis state. -/
theorem basis_vector_eq_f_to_vec (dim k : Nat) (hk : k < 2 ^ dim) :
    basis_vector (2 ^ dim) k = f_to_vec dim (nat_to_funbool dim k) := by
  unfold f_to_vec
  rw [funbool_to_nat_nat_to_funbool dim k hk]

/-- Two square matrices are equal if they agree on every basis state. -/
theorem matrix_eq_of_f_to_vec {dim : Nat} (A B : Square dim)
    (h : ∀ g : Nat → Bool, A * f_to_vec dim g = B * f_to_vec dim g) : A = B :=
  matrix_eq_of_basis_action A B (fun k ↦ by
    rw [basis_vector_eq_f_to_vec dim k.val k.isLt]
    exact h _)

/-! ## Wire permutations -/

section Perm

variable {dim : Nat} (σ : Equiv.Perm (Fin dim))

/-- The wire `q` goes to `σ q`; the wires beyond `dim` stay. -/
def permWire (q : Nat) : Nat := if h : q < dim then (σ ⟨q, h⟩ : Nat) else q

/-- The bits after moving wire `q` to wire `σ q`: the bit at `j < dim` is the old bit at
`σ⁻¹ j`. -/
def wireMove (g : Nat → Bool) : Nat → Bool :=
  fun j ↦ if h : j < dim then g (σ.symm ⟨j, h⟩) else g j

/-- The basis index after the move. -/
def permIdx (k : Nat) : Nat := funbool_to_nat dim (wireMove σ (nat_to_funbool dim k))

/-- The basis permutation of `σ`. -/
noncomputable def permOp : Square dim :=
  Matrix.of fun i j ↦ if (i : Nat) = permIdx σ (j : Nat) then 1 else 0

theorem permWire_lt (q : Nat) (hq : q < dim) : permWire σ q < dim := by
  unfold permWire; rw [dif_pos hq]; exact (σ ⟨q, hq⟩).isLt

theorem permWire_ge (q : Nat) (hq : dim ≤ q) : permWire σ q = q := by
  unfold permWire; rw [dif_neg (by omega)]

theorem wireMove_permWire (g : Nat → Bool) (q : Nat) (hq : q < dim) :
    wireMove σ g (permWire σ q) = g q := by
  unfold wireMove permWire
  rw [dif_pos hq, dif_pos (σ ⟨q, hq⟩).isLt]
  simp

theorem wireMove_congr (f g : Nat → Bool) (h : ∀ i, i < dim → f i = g i) :
    ∀ i, i < dim → wireMove σ f i = wireMove σ g i := by
  intro i hi
  unfold wireMove
  rw [dif_pos hi, dif_pos hi]
  exact h _ (σ.symm ⟨i, hi⟩).isLt

/-- Moving back undoes the move. -/
theorem wireMove_symm (g : Nat → Bool) :
    ∀ i, i < dim → wireMove σ.symm (wireMove σ g) i = g i := by
  intro i hi
  unfold wireMove
  rw [dif_pos hi, dif_pos (σ.symm.symm ⟨i, hi⟩).isLt]
  simp

theorem wireMove_symm' (g : Nat → Bool) :
    ∀ i, i < dim → wireMove σ (wireMove σ.symm g) i = g i := by
  have h := wireMove_symm σ.symm g
  simpa using h

/-- ★ **The basis permutation moves the bits.** -/
theorem permOp_f_to_vec (g : Nat → Bool) :
    permOp σ * f_to_vec dim g = f_to_vec dim (wireMove σ g) := by
  ext i jj
  have hj : jj = 0 := Subsingleton.elim _ _
  subst hj
  unfold f_to_vec
  rw [mul_basis_vector_apply _ _ (funbool_to_nat_lt dim g), basis_vector_apply]
  simp only [permOp, permIdx, Matrix.of_apply]
  have hAB := funbool_to_nat_congr dim (wireMove σ (nat_to_funbool dim (funbool_to_nat dim g)))
    (wireMove σ g) (wireMove_congr σ _ _ (fun i hi ↦ nat_to_funbool_funbool dim g i hi))
  simp only [hAB]

theorem permIdx_lt (k : Nat) : permIdx σ k < 2 ^ dim := funbool_to_nat_lt _ _

/-- The inverse permutation's index undoes the index. -/
theorem permIdx_symm (k : Nat) (hk : k < 2 ^ dim) : permIdx σ.symm (permIdx σ k) = k := by
  unfold permIdx
  rw [funbool_to_nat_congr dim (wireMove σ.symm (nat_to_funbool dim
      (funbool_to_nat dim (wireMove σ (nat_to_funbool dim k))))) (nat_to_funbool dim k)
    (fun i hi ↦ by
      rw [wireMove_congr σ.symm _ (wireMove σ (nat_to_funbool dim k))
        (fun j hj ↦ nat_to_funbool_funbool dim _ j hj) i hi]
      exact wireMove_symm σ _ i hi),
    funbool_to_nat_nat_to_funbool dim k hk]

theorem permIdx_symm' (k : Nat) (hk : k < 2 ^ dim) : permIdx σ (permIdx σ.symm k) = k := by
  have h := permIdx_symm σ.symm k hk
  simpa using h

/-- ★ **The adjoint is the inverse permutation.** -/
theorem permOp_conjTranspose : (permOp σ)ᴴ = permOp σ.symm := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permOp, Matrix.of_apply]
  by_cases h : (j : Nat) = permIdx σ i
  · rw [if_pos h, if_pos (by rw [h, permIdx_symm σ i i.isLt])]
    simp
  · rw [if_neg h, if_neg (fun h' ↦ h (by rw [h', permIdx_symm' σ j j.isLt]))]
    simp

theorem permOp_symm_mul : permOp σ.symm * permOp σ = 1 := by
  apply matrix_eq_of_f_to_vec
  intro g
  rw [Matrix.mul_assoc, permOp_f_to_vec, permOp_f_to_vec, Matrix.one_mul]
  exact f_to_vec_congr dim _ _ (wireMove_symm σ g)

theorem permOp_mul_symm : permOp σ * permOp σ.symm = 1 := by
  have h := permOp_symm_mul σ.symm
  simpa using h

theorem permOp_conjTranspose_mul : (permOp σ)ᴴ * permOp σ = 1 := by
  rw [permOp_conjTranspose, permOp_symm_mul]

theorem permOp_mul_conjTranspose : permOp σ * (permOp σ)ᴴ = 1 := by
  rw [permOp_conjTranspose, permOp_mul_symm]

/-- The moved bits of a single update. -/
theorem wireMove_update (g : Nat → Bool) (n : Nat) (hn : n < dim) (b : Bool) :
    ∀ i, i < dim → wireMove σ (update (wireMove σ.symm g) n b) i =
      update g (permWire σ n) b i := by
  intro i hi
  unfold wireMove
  rw [dif_pos hi]
  by_cases hin : i = permWire σ n
  · subst hin
    have key : σ.symm ⟨permWire σ n, hi⟩ = ⟨n, hn⟩ := by
      apply σ.injective
      apply Fin.ext
      simp [permWire, dif_pos hn]
    simp only [key, update_eq]
  · have hne : ((σ.symm ⟨i, hi⟩ : Fin dim) : Nat) ≠ n := by
      intro h
      apply hin
      have h1 : σ.symm ⟨i, hi⟩ = ⟨n, hn⟩ := Fin.ext h
      have h2 : (⟨i, hi⟩ : Fin dim) = σ ⟨n, hn⟩ := by rw [← h1]; simp
      unfold permWire
      rw [dif_pos hn, ← h2]
    rw [update_neq _ _ _ _ hin, update_neq _ _ _ _ hne, dif_pos (σ.symm ⟨i, hi⟩).isLt]
    simp

/-- ★★ **A wire permutation moves a padded gate from wire `n` to wire `σ n`**, for every
`2 × 2` matrix. -/
theorem permOp_pad_u (n : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    permOp σ * pad_u dim n M * (permOp σ)ᴴ = pad_u dim (permWire σ n) M := by
  by_cases hn : n < dim
  · apply matrix_eq_of_f_to_vec
    intro g
    rw [permOp_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, permOp_f_to_vec,
      pad_u_f_to_vec dim n hn, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, permOp_f_to_vec,
      permOp_f_to_vec, pad_u_f_to_vec dim (permWire σ n) (permWire_lt σ n hn)]
    have hb : wireMove σ.symm g n = g (permWire σ n) := by
      unfold wireMove permWire; simp [hn]
    rw [hb, f_to_vec_congr dim _ _ (wireMove_update σ g n hn false),
      f_to_vec_congr dim _ _ (wireMove_update σ g n hn true)]
  · rw [pad_u_ill_typed M (by omega), permWire_ge σ n (by omega), pad_u_ill_typed M (by omega),
      Matrix.mul_zero, Matrix.zero_mul]

/-- A product's conjugate is the product of the conjugates. -/
theorem permOp_conj_mul (A B : Square dim) :
    permOp σ * (A * B) * (permOp σ)ᴴ =
      (permOp σ * A * (permOp σ)ᴴ) * (permOp σ * B * (permOp σ)ᴴ) := by
  have h := permOp_conjTranspose_mul σ
  calc permOp σ * (A * B) * (permOp σ)ᴴ
      = permOp σ * A * ((permOp σ)ᴴ * permOp σ) * B * (permOp σ)ᴴ := by
        rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- ★ **A wire permutation moves a controlled gate.** -/
theorem permOp_pad_ctrl (m n : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    permOp σ * pad_ctrl dim m n M * (permOp σ)ᴴ = pad_ctrl dim (permWire σ m) (permWire σ n) M := by
  unfold pad_ctrl
  rw [Matrix.mul_add, Matrix.add_mul, permOp_pad_u, permOp_conj_mul, permOp_pad_u, permOp_pad_u]

/-- ★ **A wire permutation moves a measurement projector.** -/
theorem permOp_proj (q : Nat) (b : Bool) :
    permOp σ * BaseUCom.proj q dim b * (permOp σ)ᴴ = BaseUCom.proj (permWire σ q) dim b := by
  unfold BaseUCom.proj
  exact permOp_pad_u σ q _

end Perm

#verify_clean pad_u_f_to_vec
#verify_clean matrix_eq_of_f_to_vec
#verify_clean permOp_f_to_vec
#verify_clean permOp_conjTranspose
#verify_clean permOp_symm_mul
#verify_clean permOp_pad_u
#verify_clean permOp_pad_ctrl
#verify_clean permOp_proj

end FormalRV.Framework
