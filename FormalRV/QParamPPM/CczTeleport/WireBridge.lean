import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryPauli
import FormalRV.Compile.Passes.Ccz.CczAlgebra
import FormalRV.Core.UnitarySem.SkipIdEquivalences

/-!
# Little-endian wire operators and padded gates

`Compile/Passes` states its operator algebra with `wireOp n w U` on little-endian indices;
`BaseCom` pads gates with `pad_u dim q U` on big-endian indices.  Conjugation by the bit-reversal
permutation (`Dictionary.revPerm`) is a multiplicative, adjoint-preserving involution
(`rv`) that carries the first to the second for every `2 × 2` matrix (`rv_wireOp`).

* `rv_mul`, `rv_one`, `rv_add`, `rv_smul`, `rv_conjTranspose`, `rv_rv`: the algebra.
* `rv_wireOp`: the Pauli case is the gate dictionary; the general case is linearity.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView
open FormalRV.Descent
open FormalRV.PauliRotation (axisMat kindFn opsMat pkindToBQ)
open FormalRV.PPM.Prog (PKind)
open FormalRV.QParamSpecPPM.GateDictionary (pauliMatrix pauli_factor_dictionary)

/-- Conjugation by the bit reversal. -/
noncomputable def rv (n : Nat) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Dictionary.revPerm n * M * Dictionary.revPerm n

variable {n : Nat}

theorem rv_mul (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : rv n (A * B) = rv n A * rv n B :=
  (Dictionary.revPerm_conj_mul n A B).symm

theorem rv_one : rv n 1 = 1 := by
  simp only [rv, Matrix.mul_one, Dictionary.revPerm_mul_self]

theorem rv_add (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : rv n (A + B) = rv n A + rv n B := by
  simp only [rv, Matrix.mul_add, Matrix.add_mul]

theorem rv_sub (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : rv n (A - B) = rv n A - rv n B := by
  simp only [rv, Matrix.mul_sub, Matrix.sub_mul]

theorem rv_smul (c : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : rv n (c • A) = c • rv n A := by
  simp only [rv, Matrix.mul_smul, Matrix.smul_mul]

theorem rv_zero : rv n 0 = 0 := by simp only [rv, Matrix.mul_zero, Matrix.zero_mul]

theorem rv_rv (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : rv n (rv n A) = A :=
  Dictionary.revPerm_conj_conj n A

theorem rv_conjTranspose (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : rv n Aᴴ = (rv n A)ᴴ := by
  simp only [rv, Matrix.conjTranspose_mul, Dictionary.revPerm_conjTranspose, Matrix.mul_assoc]

/-! ## Single-wire operators -/

private theorem kindFn_single (q : Nat) (k : PKind) :
    kindFn [⟨q, k⟩] = fun i ↦ if i = q then pkindToBQ k else FormalRV.BQCode.Pauli.I := by
  funext i
  simp only [kindFn, List.find?_cons, List.find?_nil]
  by_cases h : i = q
  · subst h; simp
  · have h' : (q == i) = false := by simpa using Ne.symm h
    rw [h']
    simp [h]

theorem axisMat_single (q : Fin n) (k : PKind) :
    axisMat n [⟨q, k⟩] = wireOp n q (pkindToBQ k).toMatrix := by
  rw [axisMat, kindFn_single]
  exact opsMat_single n q (pkindToBQ k)

private theorem pauliMatrix_eq (k : PKind) :
    (pkindToBQ k).toMatrix = pauliMatrix k := by
  cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pkindToBQ, FormalRV.BQCode.Pauli.toMatrix, pauliMatrix, σx, σy, σz]

theorem rv_wireOp_pauli (q : Fin n) (k : PKind) :
    rv n (wireOp n q (pauliMatrix k)) = pad_u n q (pauliMatrix k) := by
  have h := pauli_factor_dictionary n ⟨q, k⟩ q.isLt
  rw [axisMat_single, pauliMatrix_eq] at h
  exact h

/-- Every `2 × 2` matrix in the Pauli basis. -/
private theorem pauli_basis (U : Matrix (Fin 2) (Fin 2) ℂ) :
    U = ((U 0 0 + U 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((U 0 1 + U 1 0) / 2) • pauliMatrix .x +
      (Complex.I * (U 0 1 - U 1 0) / 2) • pauliMatrix .y +
      ((U 0 0 - U 1 1) / 2) • pauliMatrix .z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMatrix, σx, σy, σz] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- ★ **The bit reversal carries a wire operator to the padded gate**, for every `2 × 2` matrix. -/
theorem rv_wireOp (q : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    rv n (wireOp n q U) = pad_u n q U := by
  rw [pauli_basis U]
  simp only [wireOp_add, wireOp_smul, rv_add, rv_smul, wireOp_one, rv_one, rv_wireOp_pauli,
    pad_u_add, pad_u_smul, pad_u_one q.isLt]

end FormalRV.QParamPPM.CczTeleport
