import FormalRV.Compile.System.Physical.SystemPrimitiveChannels

/-!
Adversarial controls for channel scheduling. Averaging a measurement's outcomes can hide
an invalid swap, so the scheduling interface proves every retained branch. The reset rules
are also instantiated for all three controlled Pauli axes on arbitrary input matrices.
-/

namespace FormalRV.Examples.SplitBinding.ChannelControls

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.Compile
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open Matrix FormalRV.PauliRotation

theorem averaged_readout_commutes_with_flip :
    Function.Commute (krausApply (dim := 1) [X1])
      (krausApply [projHalf Z1 false, projHalf Z1 true]) := by
  intro ρ
  change X1 * (projHalf Z1 false * ρ * (projHalf Z1 false)ᴴ +
    (projHalf Z1 true * ρ * (projHalf Z1 true)ᴴ + 0)) * X1ᴴ + 0 =
    projHalf Z1 false * (X1 * ρ * X1ᴴ + 0) * (projHalf Z1 false)ᴴ +
    (projHalf Z1 true * (X1 * ρ * X1ᴴ + 0) * (projHalf Z1 true)ᴴ + 0)
  rw [projHalf_Z1_false, projHalf_Z1_true]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Fin.sum_univ_succ] <;> norm_num [X1, Fin.sum_univ_succ]
  all_goals
    apply Finset.sum_eq_zero
    intro x _
    fin_cases x <;> norm_num

/-- The same proposed swap changes the retained zero outcome on the concrete state |0><0|. -/
theorem retained_readout_changes_under_flip :
    krausApply (dim := 1) [X1]
        (krausApply [projHalf Z1 false] (projHalf Z1 false)) ≠
      krausApply [projHalf Z1 false]
        (krausApply [X1] (projHalf Z1 false)) := by
  intro equal
  change X1 * (projHalf Z1 false * projHalf Z1 false * (projHalf Z1 false)ᴴ + 0) *
    X1ᴴ + 0 = projHalf Z1 false * (X1 * projHalf Z1 false * X1ᴴ + 0) *
      (projHalf Z1 false)ᴴ + 0 at equal
  rw [projHalf_Z1_false] at equal
  have entry := congrFun (congrFun equal 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Fin.sum_univ_succ] at entry
  norm_num [X1] at entry

theorem retained_readout_does_not_commute :
    ¬ Function.Commute (krausApply (dim := 1) [X1])
      (krausApply [projHalf Z1 false]) := by
  intro h
  exact retained_readout_changes_under_flip (h (projHalf Z1 false))

/-- Reset is a complete nonunitary channel; no zero-input hypothesis appears here. -/
theorem controlled_reset (kind : FormalRV.PPM.Prog.PKind) (ρ : DensityMat 4) :
    krausApply [(SystemCheckPhase.Resolved.controlled 0 1 kind).matrix 4]
        (BaseCom.c_eval (FormalRV.QParamSpec.QParamSpec.Meaning.resetAt 4 1) ρ) =
      BaseCom.c_eval (FormalRV.QParamSpec.QParamSpec.Meaning.resetAt 4 1)
        (krausApply [(SystemCheckPhase.Resolved.controlled 0 1 kind).matrix 4] ρ) :=
  SystemPrimitiveChannels.primitive_reset_commute 4 (.controlled 0 1 kind)
    (by simp [SystemPrimitiveIndependence.Valid]) 2
    (by simp [SystemPrimitiveIndependence.operands]) ρ

theorem reset_on_target_fails_separation :
    ¬ (1 ∉ SystemPrimitiveIndependence.operands (.controlled 0 1 .x)) := by
  decide +kernel

#verify_clean averaged_readout_commutes_with_flip
#verify_clean retained_readout_changes_under_flip
#verify_clean retained_readout_does_not_commute
#verify_clean controlled_reset
#verify_clean reset_on_target_fails_separation

end FormalRV.Examples.SplitBinding.ChannelControls
