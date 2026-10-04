import FormalRV.Compile.Code.ExactCodeEncoder
import FormalRV.Examples.SignedExtraction.Maintenance
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A nonzero, trace-one witness prevents the signed-code preservation example from being
discharged only on the zero matrix. Exact Gaussian-integer arithmetic checks both actions.+-/
namespace FormalRV.Examples.SignedExtraction.MaintenanceWitness
open FormalRV.Compile
open FormalRV.Examples.SignedExtraction.yy_negative
open scoped ComplexOrder
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def exactState : Matrix (Fin 4) (Fin 4) GaussianInt :=
  fun i j ↦ if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then 1 else 0

/-- The normalized |00> + |11> Bell density, fixed by the negative YY stabilizer. -/
noncomputable def state : SystemSurgeryQuantum.Density 2 :=
  (1 / 2 : ℂ) • exactState.map GaussianInt.toComplex

theorem exact_fixed : ∀ row ∈ code.stabs,
    ExactCodeEncoder.exactSigned 2 (MaintenanceQuantum.placed code 2 0 row) * exactState =
      exactState ∧
    exactState * ExactCodeEncoder.exactSigned 2 (MaintenanceQuantum.placed code 2 0 row) =
      exactState := by decide +kernel

theorem in_code : MaintenanceQuantum.InCode code 2 0 state := by
  intro row member
  obtain ⟨left, right⟩ := exact_fixed row member
  have hl := congrArg (Matrix.map · GaussianInt.toComplex) left
  have hr := congrArg (Matrix.map · GaussianInt.toComplex) right
  simp only [Matrix.map_mul, ExactCodeEncoder.exactSigned_correct] at hl hr
  rw [ExactCodeEncoder.exactSigned_correct 2 (MaintenanceQuantum.placed code 2 0 row)] at hr
  constructor
  · simpa only [state, Matrix.mul_smul] using congrArg ((1 / 2 : ℂ) • ·) hl
  · simpa only [state, Matrix.smul_mul] using congrArg ((1 / 2 : ℂ) • ·) hr

theorem entry : state 0 0 = 1 / 2 := by
  norm_num [state, exactState, Matrix.map_apply]

theorem nonzero : state ≠ 0 := by
  intro h
  have he := congrArg (fun m ↦ m 0 0) h
  change state 0 0 = 0 at he
  rw [entry] at he
  norm_num at he

theorem trace_one : Matrix.trace state = 1 := by
  have exactTrace : Matrix.trace exactState = 2 := by decide +kernel
  have mapped := congrArg GaussianInt.toComplex exactTrace
  have traceMap : Matrix.trace (exactState.map GaussianInt.toComplex) = (2 : ℂ) := by
    simpa only [Matrix.trace, Matrix.map_apply, map_sum, map_ofNat] using mapped
  rw [state, Matrix.trace_smul, traceMap]
  norm_num

theorem positive : state.PosSemidef := by
  let v : Fin 4 → ℂ := fun i ↦ if i = 0 ∨ i = 3 then 1 else 0
  have shape : exactState.map GaussianInt.toComplex = Matrix.vecMulVec v (star v) := by
    ext i j
    by_cases hi : i = 0 ∨ i = 3 <;> by_cases hj : j = 0 ∨ j = 3 <;>
      simp [exactState, v, hi, hj, Matrix.vecMulVec, Matrix.map_apply]
  have hp := (Matrix.posSemidef_vecMulVec_self_star v).smul
    (show (0 : ℂ) ≤ 1 / 2 by norm_num [Complex.nonneg_iff])
  rw [← shape] at hp
  exact hp

theorem actual_zero_branch :
    MaintenanceQuantum.run 2 3 program.env dataOps [false, false, false] state = some state := by
  simpa using Maintenance.yy_negative.preserves state in_code [false, false, false] rfl

theorem actual_impossible_branch :
    MaintenanceQuantum.run 2 3 program.env dataOps [false, true, false] state = some 0 := by
  simpa using Maintenance.yy_negative.preserves state in_code [false, true, false] rfl

#verify_clean exact_fixed
#verify_clean in_code
#verify_clean entry
#verify_clean nonzero
#verify_clean trace_one
#verify_clean positive
#verify_clean actual_zero_branch
#verify_clean actual_impossible_branch
end FormalRV.Examples.SignedExtraction.MaintenanceWitness
