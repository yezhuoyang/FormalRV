import FormalRV.Examples.EncoderPhase.SplitAllocation
import FormalRV.Examples.EncoderPhase.PhysicalControls

/-! Structural plan acceptance is not an initialization or logical-state proof. Unknown
continuation leaves are rejected, and an incomplete allocation inventory remains visible. -/
namespace FormalRV.Examples.EncoderPhase.PreparationPlanControls

set_option autoImplicit false

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg PhysicalExecution

def unsupported : SysOp := {PhysicalControls.decoder with kind := .idleExtract (.lit 1) (.lit 1)}

theorem unsupported_suffix_rejected :
    (SystemPreparationPlan.read Automatic.env block (Baseline.ops ++ [unsupported])).isNone := by
  decide +kernel

def incompleteOps := SplitAllocation.ops.filter fun op ↦
  !(SystemPreparationPlan.isAllocation op &&
    decide (Lifetimes.keysOf Automatic.env 1 op.qubits = [(.anc, 1)]))

def partialPlan :=
  (SystemPreparationPlan.read Automatic.env block incompleteOps).get (by decide +kernel)

theorem partial_inventory : partialPlan.prepared = [(0 : Fin 3), 2] := rfl

theorem word_alone_is_insufficient :
    EncoderCodeContract.check LivePreparation.ambientCode partialPlan.gates = true ∧
      partialPlan.prepared ≠ [(0 : Fin 3), 1, 2] := by
  constructor <;> decide +kernel

#verify_clean unsupported_suffix_rejected
#verify_clean partial_inventory
#verify_clean word_alone_is_insufficient

end FormalRV.Examples.EncoderPhase.PreparationPlanControls
