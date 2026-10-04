import FormalRV.Examples.GE2021PreparationShared.CallerTrace
import FormalRV.QParamSpecSys.Normalization.OperandNormalizationAdmission

/-! Reuse static instruction and factory admission across register relocation, time
translation and source normalization. The same fixed machine supplies all durations. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerPrimitiveAdmission
open FormalRV.System.SysProg QParamSpecSys VerifiedResources
open EncoderInput (env)
open RelocatedOperations (atEpoch)
set_option autoImplicit false
set_option Elab.async false

theorem saved_supported : RetainedPreparation.ops.all (supported env) = true := by
  apply List.all_eq_true.mpr
  intro op member
  have present : op ∈ WholeSource.operations :=
    RetainedPreparation.partition ▸ List.mem_append_left _ member
  have saved := List.all_eq_true.mp WholeStatic.checked op present
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp saved).1).1).1

theorem saved_factories : RetainedPreparation.ops.all (factoryFits Input.timing env []) =
    true := by
  apply List.all_eq_true.mpr
  intro op member
  have present : op ∈ WholeSource.operations :=
    RetainedPreparation.partition ▸ List.mem_append_left _ member
  have saved := List.all_eq_true.mp WholeStatic.checked op present
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp saved).1).1).2

theorem call_supported (abase sbase epoch : Nat) :
    (atEpoch abase sbase epoch).all (supported env) = true := by
  rw [← OperandNormalizationAdmission.supported, RelocatedOperations.normalized_epoch]
  simp only [RetainedRelocation.operations, List.all_map, Function.comp_def,
    RegisterOffsetAdmission.supported]
  exact saved_supported

theorem call_factories (abase sbase epoch : Nat) :
    (atEpoch abase sbase epoch).all (factoryFits Input.timing env []) = true := by
  rw [← OperandNormalizationAdmission.factories, RelocatedOperations.normalized_epoch]
  simp only [RetainedRelocation.operations, List.all_map, Function.comp_def,
    RegisterOffsetAdmission.factory]
  exact saved_factories

theorem call_timed (abase sbase epoch : Nat) :
    (atEpoch abase sbase epoch).all (MachineContract.timed Input.timing env) = true := by
  have admitted := RelocatedResources.machine_admission abase sbase epoch Input.supply
    (by decide) (by intro axis; cases axis <;> decide)
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp admitted).1).1

theorem supported : CallerTrace.operations.all (VerifiedResources.supported env) = true := by
  simp only [CallerTrace.operations, List.all_append, call_supported]
  rfl

theorem factories : CallerTrace.operations.all (factoryFits Input.timing env []) = true := by
  simp only [CallerTrace.operations, List.all_append, call_factories]
  rfl

theorem timed : CallerTrace.operations.all (MachineContract.timed Input.timing env) = true := by
  simp only [CallerTrace.operations, List.all_append, call_timed]
  rfl

#verify_clean saved_supported
#verify_clean saved_factories
#verify_clean call_supported
#verify_clean call_factories
#verify_clean call_timed
#verify_clean supported
#verify_clean factories
#verify_clean timed
end FormalRV.Examples.GE2021PreparationShared.CallerPrimitiveAdmission
