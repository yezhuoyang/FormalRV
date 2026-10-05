import FormalRV.Descent.Passes.P2bContract.Clean

/-!
# The controlled Hadamard of `ctrlH`, exactly

`ctrlH c q = ryNegC q ⨾ ctrl c (Rz q 0) ⨾ ryPosC q`.  With `R k = diag(1, e^{-iπ/2^k})` (the
language's `Rz q k`) and `H` the Hadamard matrix, the two single-wire factors are

    U⁻ = R1·R0·H·R2·H·R1            (circuit order R1, H, R2, H, R0, R1)
    U⁺ = R1·R0·H·R2·R1·R0·H·R1      (circuit order R1, H, R0, R1, R2, H, R0, R1)

and the two facts that make `ctrlH` the controlled Hadamard, phase-exactly, are

    U⁺·U⁻ = I        U⁺·R0·U⁻ = H.

(`CtrlGadget.lean` §6 checks the same two facts in floating point; here they are proved.)
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework
open Matrix Complex

/-- `diag(1, x)`. -/
def D (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, x]

theorem D_mul_D (x y : ℂ) : D x * D y = D (x * y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]

theorem D_mul_D_assoc (x y : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : D x * (D y * M) = D (x * y) * M := by
  rw [← Matrix.mul_assoc, D_mul_D]

theorem D_one : D 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

theorem σi_eq_one : σi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σi]

theorem rotation_diag (θ : ℝ) : rotation 0 0 θ = D (Complex.exp ((θ : ℂ) * I)) := by
  unfold rotation D
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem exp_rot (θ : ℝ) : Complex.exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `R k`, the language's `Rz q k`, as a 2×2 matrix. -/
noncomputable def Rk (k : Nat) : Matrix (Fin 2) (Fin 2) ℂ := rotation 0 0 (-(Real.pi / (2 : ℝ) ^ k))

theorem Rk0 : Rk 0 = D (-1) := by
  rw [Rk, rotation_diag, exp_rot]
  norm_num

theorem Rk1 : Rk 1 = D (-I) := by
  rw [Rk, rotation_diag, exp_rot]
  simp [Real.cos_neg, Real.sin_neg]

/-- `e^{-iπ/4}`. -/
noncomputable def e2 : ℂ := (Real.sqrt 2 / 2 : ℝ) - (Real.sqrt 2 / 2 : ℝ) * I

theorem Rk2 : Rk 2 = D e2 := by
  rw [Rk, rotation_diag, exp_rot, e2]
  have h4 : Real.pi / (2 : ℝ) ^ 2 = Real.pi / 4 := by norm_num
  rw [h4, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring_nf

theorem sqrt2_mul_self_C : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  exact_mod_cast h

theorem e2_sq : e2 * e2 = -I := by
  unfold e2
  push_cast
  have hs := sqrt2_mul_self_C
  linear_combination ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) / 4) * Complex.I_mul_I + (-I / 2) * hs

theorem hM_hM_assoc (M : Matrix (Fin 2) (Fin 2) ℂ) : hMatrix * (hMatrix * M) = M := by
  rw [← Matrix.mul_assoc, hMatrix_mul_hMatrix, σi_eq_one, Matrix.one_mul]

theorem D_one_mul (M : Matrix (Fin 2) (Fin 2) ℂ) : D 1 * M = M := by rw [D_one, Matrix.one_mul]

theorem hM_Dneg_hM (M : Matrix (Fin 2) (Fin 2) ℂ) : hMatrix * (D (-1) * (hMatrix * M)) = σx * M := by
  have h : hMatrix * (D (-1) * hMatrix) = σx := by
    have hs := sqrt2_mul_self_C
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hMatrix, D, σx, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination (1/2 : ℂ) * hs
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc hMatrix, h]

theorem D_σx_D (x y : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    D x * (σx * (D y * M)) = !![0, y; x, 0] * M := by
  have h : D x * (σx * D y) = !![0, y; x, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, σx, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (D x), h]

theorem e2_I_e2 : e2 * (I * e2) = 1 := by
  rw [mul_comm I e2, ← mul_assoc, e2_sq]
  linear_combination (-1 : ℂ) * Complex.I_mul_I

/-- `U⁻`: `ryNegC`'s matrix. -/
noncomputable def Uneg : Matrix (Fin 2) (Fin 2) ℂ :=
  Rk 1 * (Rk 0 * (hMatrix * (Rk 2 * (hMatrix * Rk 1))))

/-- `U⁺`: `ryPosC`'s matrix. -/
noncomputable def Upos : Matrix (Fin 2) (Fin 2) ℂ :=
  Rk 1 * (Rk 0 * (hMatrix * (Rk 2 * (Rk 1 * (Rk 0 * (hMatrix * Rk 1))))))

/-- ★ `U⁺ · U⁻ = I`, with no leftover phase (a phase would be observable under the control). -/
theorem Upos_Uneg : Upos * Uneg = 1 := by
  unfold Upos Uneg
  simp only [Matrix.mul_assoc, Rk0, Rk1, Rk2, D_mul_D_assoc]
  simp only [mul_neg, neg_mul, neg_neg, mul_one, Complex.I_mul_I, D_one_mul, hM_hM_assoc]
  have h1 : e2 * I * e2 = 1 := by rw [mul_assoc]; exact e2_I_e2
  rw [D_mul_D_assoc, h1, D_one_mul, hM_hM_assoc, D_mul_D]
  have h2 : I * -I = 1 := by linear_combination (-1 : ℂ) * Complex.I_mul_I
  rw [h2, D_one]

/-- ★★ `U⁺ · R0 · U⁻ = H`: the conjugation that makes `ctrl c (Rz q 0)` a controlled Hadamard. -/
theorem Upos_R0_Uneg : Upos * (Rk 0 * Uneg) = hMatrix := by
  unfold Upos Uneg
  simp only [Matrix.mul_assoc, Rk0, Rk1, Rk2, D_mul_D_assoc]
  simp only [mul_neg, neg_mul, neg_neg, mul_one, Complex.I_mul_I, D_one_mul, hM_hM_assoc]
  have h1 : I * (1 * I) = -1 := by rw [one_mul]; exact Complex.I_mul_I
  rw [h1, hM_Dneg_hM, D_σx_D]
  have hs := sqrt2_mul_self_C
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hsdef
  ext i j
  fin_cases i <;> fin_cases j
  · simp [hMatrix, D, e2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(s ^ 3) / 8) * Complex.I_mul_I + (s / 4) * hs
  · simp [hMatrix, D, e2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination ((s ^ 3) / 8 * (I - 2)) * Complex.I_mul_I + (s / 4) * hs
  · simp [hMatrix, D, e2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination ((s ^ 3) / 8 * (I - 2)) * Complex.I_mul_I + (s / 4) * hs
  · simp [hMatrix, D, e2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination ((s ^ 3) / 8 * (2 - I * I)) * Complex.I_mul_I + (-(s / 4)) * hs


variable {dim : Nat}

/-- ★★★ **`ctrlH` is the controlled Hadamard, exactly**, as matrices on `dim` wires: the
conjugation of the controlled `Z` by `U⁺`/`U⁻` on the target. -/
theorem ctrlH_frame {c t : Nat} (ht : t < dim) (hct : c ≠ t) :
    pad_u dim t Upos * (frameM dim c (pad_u dim t (Rk 0)) * pad_u dim t Uneg) =
      frameM dim c (pad_u dim t hMatrix) := by
  have hcomm : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), pad_u dim t A * pad_u dim c B = pad_u dim c B * pad_u dim t A :=
    fun A B ↦ pad_u_disjoint_comm' dim t c A B (Ne.symm hct)
  have e1 : pad_u dim t Upos * (pad_u dim c proj0 * pad_u dim t Uneg) = pad_u dim c proj0 := by
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, pad_u_mul_pad_u, Upos_Uneg, ← σi_eq_one,
      pad_u_id ht, Matrix.mul_one]
  have e2' : pad_u dim t Upos * (pad_u dim c proj1 * pad_u dim t (Rk 0) * pad_u dim t Uneg) =
      pad_u dim c proj1 * pad_u dim t hMatrix := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pad_u dim t Upos), hcomm, Matrix.mul_assoc,
      pad_u_mul_pad_u, pad_u_mul_pad_u, Upos_R0_Uneg]
  unfold frameM
  rw [Matrix.add_mul, Matrix.mul_add, e1, e2']

end FormalRV.Descent.Passes.P2bContract
