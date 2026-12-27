import FormalRV.Compile.System.Protocol.SystemSurgeryTensor
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Surgery controlled-X matrices agree with the Boolean CNOT action

This module proves that the controlled-X matrices used by the retained-word surgery interpretation agree
with the repository's independent `Gate.applyNat` CNOT action; `applyMat` is the existing permutation
matrix of that Boolean action. `cnot_projector` removes the common phase of the rotation dictionary,
`cnot_control_high` and `cnot_target_high` identify check-to-data and data-to-check CNOTs with the
canonical controlled-X and target-parity primitives, and `signed_single_eq_axis`, `axis_data_reindex`
and `axis_check_reindex` relate single-site words and axes to the surgery tensor.

## Conventions and scope

The fresh check occupies high wire `n`, while each data wire `q` must satisfy `q < n`; both matrix
indices use the explicit surgery tensor equivalence. The proof reuses the two existing CNOT rotation
theorems and cancels their common nonzero global phase. No gate, circuit, or channel interpreter is
defined here. `Framework.Gate` has no CZ or CY constructor, so this Boolean endpoint makes no claim about
their phases. Physical address placement, preparation, readout and routing remain separate contracts.
-/

namespace FormalRV.Compile.SystemPrimitive

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.PPM.Prog (PKind)
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryTensor
open FormalRV.Compile.SignedPauliMatrix FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.SystemControlled
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

/-- The recognized dense single-site word agrees with the existing sparse axis interpreter. -/
theorem signed_single_eq_axis (n q : Nat) (kind : PKind) :
    signedMatrix n (singlePauli n q (kindPauli kind)) = axisMat n [⟨q, kind⟩] := by
  simp only [signedMatrix, singlePauli, phaseScalar, one_smul, axisMat]
  apply opsMat_congr
  intro i hi
  by_cases hqi : q = i
  · subst i
    cases kind <;> simp [pauliAt, hi, kindFn_single,
      kindPauli, pauliBQ, pkindToBQ]
  · cases kind <;> simp [pauliAt, hi, kindFn_single, hqi, kindPauli, pauliBQ]

/-- An addressed data axis is unchanged when the fresh high-bit check is adjoined. -/
theorem axis_data_reindex (n q : Nat) (kind : PKind) (hq : q < n) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (axisMat (n + 1) [⟨q, kind⟩]) =
      axisMat n [⟨q, kind⟩] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change opsMat (n + 1) (kindFn [⟨q, kind⟩])
      (surgeryIndex n (i, a)) (surgeryIndex n (j, b)) =
    opsMat n (kindFn [⟨q, kind⟩]) i j * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b
  rw [opsMat_highBit, kindFn_single, ite_eq_right (by omega),
    FormalRV.BQCode.Pauli.toMatrix_I_eq_one]

/-- An axis on the fresh high wire acts only on the canonical check tensor factor. -/
theorem axis_check_reindex (n : Nat) (kind : PKind) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (axisMat (n + 1) [⟨n, kind⟩]) =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ (pkindToBQ kind).toMatrix := by
  have hprefix : opsMat n (kindFn [⟨n, kind⟩]) = 1 := by
    calc
      _ = opsMat n (fun _ => FormalRV.BQCode.Pauli.I) := by
        apply opsMat_congr
        intro i hi
        rw [kindFn_single, ite_eq_right (by omega)]
      _ = 1 := opsMat_one n
  ext ⟨i, a⟩ ⟨j, b⟩
  change opsMat (n + 1) (kindFn [⟨n, kind⟩])
      (surgeryIndex n (i, a)) (surgeryIndex n (j, b)) =
    (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j * (pkindToBQ kind).toMatrix a b
  rw [opsMat_highBit, hprefix, kindFn_single, ite_eq_left rfl]

/-- Remove only the proved rotation dictionary's common phase to expose the independent
Boolean CNOT matrix. The control and target are distinct, declared in-range wires. -/
theorem cnot_projector (width c t : Nat) (hct : c ≠ t) (hc : c < width) (ht : t < width) :
    applyMat width (.CX c t) = (2 : ℂ)⁻¹ •
      (1 + axisMat width [⟨c, .z⟩] + axisMat width [⟨t, .x⟩] -
        axisMat width [⟨c, .z⟩] * axisMat width [⟨t, .x⟩]) := by
  have phase : phaseC (Real.pi / 4) ≠ 0 := Complex.exp_ne_zero _
  apply smul_right_injective (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) phase
  exact (cnot_rots_applyNat width c t hct hc ht).symm.trans
    (cnot_rots_denote width c t hct (by omega))

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] in
/-- Projector form of the existing canonical controlled matrix. -/
theorem controlledCheck_projector (P : Matrix d d ℂ) :
    (2 : ℂ)⁻¹ • (1 + (1 : Matrix d d ℂ) ⊗ₖ Z1 + P ⊗ₖ 1 - P ⊗ₖ Z1) =
      controlledCheck P := by
  simp only [controlledCheck, projHalf_norm, sgn_false, sgn_true,
    Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  module

/-- Projector form of the existing data-parity-controlled check matrix. -/
theorem targetParity_projector (P : Matrix d d ℂ) :
    (2 : ℂ)⁻¹ • (1 + P ⊗ₖ 1 + (1 : Matrix d d ℂ) ⊗ₖ X1 - P ⊗ₖ X1) =
      targetParity P := by
  simp only [targetParity, projHalf_norm, sgn_false, sgn_true,
    Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  module

/-- A check-to-data CNOT is exactly the canonical controlled-X primitive, interpreted through
the existing Boolean gate action at actual distinct wire indices `n` and `q`. -/
theorem cnot_control_high (n q : Nat) (hq : q < n) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (applyMat (n + 1) (.CX n q)) =
      controlledCheck (signedMatrix n (singlePauli n q .X)) := by
  rw [cnot_projector (n + 1) n q (by omega) (by omega) (by omega)]
  change Matrix.reindexAlgEquiv ℂ ℂ (surgeryIndex n).symm _ = _
  simp only [map_smul, map_sub, map_add, map_mul, map_one, Matrix.reindexAlgEquiv_apply]
  rw [axis_check_reindex, axis_data_reindex n q .x hq]
  change (2 : ℂ)⁻¹ •
      (1 + (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ Z1 +
        axisMat n [⟨q, .x⟩] ⊗ₖ 1 -
          ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ Z1) *
            (axisMat n [⟨q, .x⟩] ⊗ₖ 1)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [controlledCheck_projector]
  congr 1
  exact (signed_single_eq_axis n q .x).symm

/-- A data-to-check CNOT is exactly the zero-prepared Z-check's target-parity primitive. -/
theorem cnot_target_high (n q : Nat) (hq : q < n) :
    Matrix.reindex (surgeryIndex n).symm (surgeryIndex n).symm
        (applyMat (n + 1) (.CX q n)) =
      targetParity (signedMatrix n (singlePauli n q .Z)) := by
  rw [cnot_projector (n + 1) q n (by omega) (by omega) (by omega)]
  change Matrix.reindexAlgEquiv ℂ ℂ (surgeryIndex n).symm _ = _
  simp only [map_smul, map_sub, map_add, map_mul, map_one, Matrix.reindexAlgEquiv_apply]
  rw [axis_data_reindex n q .z hq, axis_check_reindex]
  change (2 : ℂ)⁻¹ •
      (1 + axisMat n [⟨q, .z⟩] ⊗ₖ 1 +
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ X1 -
          (axisMat n [⟨q, .z⟩] ⊗ₖ 1) *
            ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ X1)) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [targetParity_projector]
  congr 1
  exact (signed_single_eq_axis n q .z).symm

#verify_clean signed_single_eq_axis
#verify_clean axis_data_reindex
#verify_clean axis_check_reindex
#verify_clean cnot_projector
#verify_clean controlledCheck_projector
#verify_clean targetParity_projector
#verify_clean cnot_control_high
#verify_clean cnot_target_high

end FormalRV.Compile.SystemPrimitive
