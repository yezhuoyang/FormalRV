import FormalRV.Examples.EncoderPhase.InterleavedAllocation
import FormalRV.Examples.EncoderPhase.PreparationPlanControls

/-! The mixed reader retains the original fixtures and refuses crossing a gate on the same
wire, even when each individual physical instruction is recognizable. -/
namespace FormalRV.Examples.EncoderPhase.InterleavedControls

set_option autoImplicit false

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg PhysicalExecution

theorem all_profiles_accepted :
    [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops, SplitAllocation.ops,
      InterleavedAllocation.ops].all
      (fun ops ↦ (SystemInterleavedPlan.read Automatic.env block ops).isSome) = true := by
  decide +kernel

def lateOverlap : SysOp := {InterleavedAllocation.ops[3] with
  qubits := [⟨.anc, .lit 0, none, none⟩] }

theorem overlap_is_a_recognizable_instruction :
    (SystemPhysicalInstrument.read Automatic.env block lateOverlap).isSome := by decide +kernel

theorem overlap_rejected :
    (SystemInterleavedPreparation.read Automatic.env block
      [InterleavedAllocation.ops[1], lateOverlap]).isNone := by decide +kernel

theorem continuation_still_checked :
    (SystemInterleavedPlan.read Automatic.env block
      (InterleavedAllocation.ops ++ [PreparationPlanControls.unsupported])).isNone := by
  decide +kernel

theorem contiguous_cut_is_incomplete :
    ((SystemPreparationPlan.read InterleavedAllocation.env block InterleavedAllocation.ops).get
      (by decide +kernel)).prepared = [0, 1] := rfl

#verify_clean all_profiles_accepted
#verify_clean overlap_is_a_recognizable_instruction
#verify_clean overlap_rejected
#verify_clean continuation_still_checked
#verify_clean contiguous_cut_is_incomplete

end FormalRV.Examples.EncoderPhase.InterleavedControls
