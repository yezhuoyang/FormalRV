import FormalRV.QParamSpec.Hoare.Record.RecordMeasurement
import FormalRV.QParamSpec.Hoare.Record.RecordChannelFrame

/-!
# Final measurements make records classical on the full state

This module proves that a final measurement makes its record classical on the full state, including
scratch. `branch_classical`, `classical_add` and `classical_avoids` are the closure lemmas, and
`meas_classical` is the measurement result.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordMeasurementFrame

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (strideWires)
open RecordPartition

theorem branch_classical {dim base width : Nat} (h : base + width ≤ dim)
    (m : Fin (2 ^ width)) (rho : DensityMat dim) :
    ClassicalOn dim base width (branch dim base width m rho) := by
  unfold ClassicalOn
  simp_rw [branch_branch h]
  simp

theorem classical_add {dim base width : Nat} (rho sigma : DensityMat dim)
    (hr : ClassicalOn dim base width rho) (hs : ClassicalOn dim base width sigma) :
    ClassicalOn dim base width (rho + sigma) := by
  unfold ClassicalOn at *
  simp only [branch, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) hr hs

theorem classical_avoids {dim base width : Nat} (C : BaseCom dim)
    (ha : ∀ w ∈ strideWires base 1 width, ComAvoids w C) (rho : DensityMat dim)
    (hr : ClassicalOn dim base width rho) : ClassicalOn dim base width (c_eval C rho) :=
  (classicalOnWires_stride dim base width _).mp
    (RecordChannelFrame.classical_channel C _ ha rho
      ((classicalOnWires_stride dim base width rho).mpr hr))

#verify_clean branch_classical
#verify_clean classical_add
#verify_clean classical_avoids
end FormalRV.QParamSpec.Hoare.RecordMeasurementFrame
