import FormalRV.Examples.ScalableResourceBounds.Causal
import FormalRV.Examples.ScalableResourceBounds.Parallel

/-! A concrete negative control: the sequential makespan is not a universal lower bound. -/
namespace FormalRV.Examples.ScalableResourceBounds.Compare
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

theorem same_machine_and_specs : Causal.machineFields = Parallel.machineFields ∧
    Causal.specFields = Parallel.specFields ∧ Causal.timing = Parallel.timing := by decide +kernel

theorem same_instructions : ProgramResourceBounds.SameInstructions Causal.raw Parallel.ops := by
  unfold ProgramResourceBounds.SameInstructions
  decide +kernel

theorem faster_admitted_execution :
    TextResourceAudit.completionNs Parallel.timing Parallel.program.env Parallel.ops < 20000 := by
  decide +kernel

#verify_clean same_instructions
#verify_clean same_machine_and_specs
#verify_clean faster_admitted_execution
end FormalRV.Examples.ScalableResourceBounds.Compare
