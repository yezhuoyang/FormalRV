import FormalRV.Examples.MixedSystemCalls.AutomaticCompositionTwoInputs
import FormalRV.QParamSpecSys.CallExecution.CallPlanAssembly

/-! Save exact caller event order independently of the memory/protocol proof constructors. -/
namespace FormalRV.Examples.MixedSystemCalls.AutomaticComposition.Two
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def items := CallPlanAssembly.entries source_services.block.registry
def events := CallPlanAssembly.sourceEvents source_services
def scheduled := events.flatMap CallPlanAssembly.Event.ops

theorem exact_source_order : scheduled = ops := by decide +kernel

#verify_clean exact_source_order
end FormalRV.Examples.MixedSystemCalls.AutomaticComposition.Two
