import FormalRV.Compile.Register.WireObservationOperators
import FormalRV.Compile.System.Physical.SystemSinglePermutation

/-! Native addressed matrices under any checked wire chart. Single-site matrices are arbitrary,
so the same theorem handles gates and nonunitary reset Kraus terms. -/
namespace FormalRV.Compile.WireObservationNative

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open scoped Kronecker

variable {source width : Nat} {ports : Fin source → Fin width}
  {H : Type*} [Fintype H] [DecidableEq H]

theorem single (a : WireObservationChart.Certificate ports H) (bounds : source ≤ width)
    (injective : Function.Injective ports) (q : Fin source) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (pad_u width (width - (ports q).val - 1) M).submatrix a.index a.index =
      (1 : Matrix H H ℂ) ⊗ₖ pad_u source (source - q.val - 1) M := by
  rw [SystemSinglePermutation.padded_expansion, SystemSinglePermutation.padded_expansion]
  simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_one_equiv,
    Pi.add_apply, Pi.smul_apply,
    WireObservationOperators.axis a bounds injective, Matrix.kronecker_add,
    Matrix.kronecker_smul, Matrix.one_kronecker_one]

theorem controlled (a : WireObservationChart.Certificate ports H) (bounds : source ≤ width)
    (injective : Function.Injective ports) (c t : Fin source) (distinct : c ≠ t)
    (kind : PKind) :
    (SystemPhasePrimitive.controlledMatrix width (ports c).val (ports t).val kind).submatrix
        a.index a.index = (1 : Matrix H H ℂ) ⊗ₖ
      SystemPhasePrimitive.controlledMatrix source c.val t.val kind := by
  rw [SystemPhasePrimitive.controlledMatrix_projector _ _ _ kind
      (fun h ↦ distinct (injective (Fin.ext h))) (ports c).isLt,
    SystemPhasePrimitive.controlledMatrix_projector _ _ _ kind
      (fun h ↦ distinct (Fin.ext h)) c.isLt]
  simp only [Matrix.submatrix_smul, Matrix.submatrix_sub, Matrix.submatrix_add,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.submatrix_one_equiv]
  rw [← Matrix.submatrix_mul_equiv _ _ a.index a.index a.index]
  simp only [WireObservationOperators.axis a bounds injective]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.kronecker_smul]
  congr 1
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases h : i = j <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]

theorem cnot (a : WireObservationChart.Certificate ports H) (bounds : source ≤ width)
    (injective : Function.Injective ports) (c t : Fin source) (distinct : c ≠ t) :
    (applyMat width (.CX (ports c).val (ports t).val)).submatrix a.index a.index =
      (1 : Matrix H H ℂ) ⊗ₖ applyMat source (.CX c.val t.val) := by
  rw [← SystemPhasePrimitive.controlledMatrix_x_eq_applyMat _ _ _
      (fun h ↦ distinct (injective (Fin.ext h))) (ports c).isLt (ports t).isLt,
    ← SystemPhasePrimitive.controlledMatrix_x_eq_applyMat _ _ _
      (fun h ↦ distinct (Fin.ext h)) c.isLt t.isLt]
  exact controlled a bounds injective c t distinct .x

#verify_clean single
#verify_clean controlled
#verify_clean cnot

end FormalRV.Compile.WireObservationNative
