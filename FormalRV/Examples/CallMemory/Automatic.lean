import FormalRV.QParamSpecSys.CallExecution.CallPlanAssembly
import FormalRV.Examples.CallMemory.Constructed
import FormalRV.Examples.CallerExecution.Constructed
import FormalRV.Examples.MixedSystemCalls.ConstructedExecution

/-! Source text to automatic mixed physical execution: no manually assembled `Plan` constructors,
callee registry, operation list, or intermediate physical states are supplied below. -/
namespace FormalRV.Examples.CallMemory.Automatic
open FormalRV.System.SysProg QParamSpecSys CallPlanAssembly
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

namespace Overlap
open Constructed
def assembled := (assembleSource source_services).get (by decide +kernel)
def constructed := source_execution assembled
theorem exact_order : (sourceEvents source_services).flatMap Event.ops = ops := by decide +kernel
theorem peak_four : ∃ output, Lifetimes.run timing program.env ops
    (Lifetimes.initial (sourceInputs source_services)) = some output ∧ output.peak ≤ 4 := by
  obtain ⟨output, ran, machineBound, _, _⟩ := constructed.2
  exact ⟨output, exact_order ▸ ran, machineBound⟩

/-- A physical-only evaluator is not being used to accept an under-reserved call. -/
theorem rejects_small_capacity :
    (build timing program.env 2 (sourceEvents source_services) []
      (QParamSpecSys.CallMemory.initial (sourceInputs source_services)) 0).isNone = true :=
  by decide +kernel

theorem rejects_unowned_step :
    (build timing program.env 4 [.internal 7 0 2000 lg] []
      (QParamSpecSys.CallMemory.initial (sourceInputs source_services)) 0).isNone = true :=
  by decide +kernel

#verify_clean constructed
#verify_clean exact_order
#verify_clean peak_four
#verify_clean rejects_small_capacity
#verify_clean rejects_unowned_step
end Overlap

namespace Caller
open FormalRV.Examples.CallerExecution.Constructed
def assembled := (assembleSource source_services).get (by decide +kernel)
def constructed := source_execution assembled
theorem exact_order : (sourceEvents source_services).flatMap Event.ops = ops := by decide +kernel
#verify_clean constructed
#verify_clean exact_order
end Caller

namespace Nested
open FormalRV.Examples.MixedSystemCalls.ConstructedExecution
def assembled := (assembleSource source_services).get (by decide +kernel)
def constructed := source_execution assembled
theorem exact_order : (sourceEvents source_services).flatMap Event.ops = ops := by decide +kernel
theorem retained_nested_reservation :
    ((entries source_services.block.registry).filterMap fun item ↦ match item with
      | .call contract => some contract.actions.length | _ => none) = [1] := by decide +kernel
#verify_clean constructed
#verify_clean exact_order
#verify_clean retained_nested_reservation
end Nested

namespace Loop
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/loop.sysprog"
def assembled := (assembleSource source_services).get (by decide +kernel)
def constructed := source_execution assembled
theorem exact_order : (sourceEvents source_services).flatMap Event.ops = ops := by decide +kernel
#verify_clean constructed
#verify_clean exact_order
end Loop
end FormalRV.Examples.CallMemory.Automatic
