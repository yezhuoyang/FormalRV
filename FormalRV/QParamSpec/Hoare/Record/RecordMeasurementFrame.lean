import FormalRV.QParamSpec.Hoare.Record.RecordChannelFrame

/-!
# Final measurements make records classical on the full state

This module proves that a final measurement makes its record classical on the full state, including
scratch. `branch_classical`, `classical_add` and `classical_avoids` are the closure lemmas, and
`classical_meas` is the measurement result.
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

theorem projector_one (dim q : Nat) (m : Fin (2 ^ 1)) :
    projector dim q 1 m = BaseUCom.proj q dim (m.val.testBit 0) := by
  simp [projector, bandProj_eq_padBand, padBand_eq_prod, padFactors, strideWires,
    BaseUCom.proj]

/-- Both measurement branches avoid the measured wire, so no record coherence is restored. -/
theorem classical_meas {dim : Nat} (q : Nat) (hq : q < dim) (A B : BaseCom dim)
    (ha : ComAvoids q A) (hb : ComAvoids q B) (rho : DensityMat dim) :
    ClassicalOn dim q 1 (c_eval (.meas q A B) rho) := by
  have hbound : q + 1 ≤ dim := by omega
  have hbranch (m : Fin (2 ^ 1)) (C : BaseCom dim) (hc : ComAvoids q C) :
      ClassicalOn dim q 1 (c_eval C (branch dim q 1 m rho)) :=
    classical_avoids C (by simpa [strideWires] using hc) _
      (branch_classical hbound m rho)
  rw [c_eval_meas]
  apply classical_add
  · simpa [branch, projector_one] using hbranch ⟨1, by decide⟩ A ha
  · simpa [branch, projector_one] using hbranch ⟨0, by decide⟩ B hb

#verify_clean branch_classical
#verify_clean classical_add
#verify_clean classical_avoids
#verify_clean projector_one
#verify_clean classical_meas

end FormalRV.QParamSpec.Hoare.RecordMeasurementFrame
