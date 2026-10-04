import FormalRV.QParamSpecSys.SourceChecks.CompletionAssembly
import FormalRV.Examples.ScalableResourceBounds.Parallel

/-! The assembler closes the original completion certificate, including nested
calls and loop trips. An impossible deadline remains a rejected proof obligation. -/
namespace FormalRV.Examples.ScalableResourceBounds.CompletionParts
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def parallelCompletion : SourceCompletion.Certificate Parallel.timing Parallel.specFields
    Parallel.program Parallel.budget.runtimeNs where
  fuel := Parallel.traversal_fuel
  accepted := by completion_by_parts

sys_def_shared nested from "FormalRV/Examples/GadgetServices/quantified_nested.sysprog"
sys_contract_fields nestedFields "spec" from
  "FormalRV/Examples/GadgetServices/quantified_nested.sysprog"
def nestedTiming := (HeaderTiming.read nested.header).get (by decide +kernel)
def nestedBudget := (AuthoredResourceSpec.readBudget nestedFields).get (by decide +kernel)
sys_nat nestedFuel := 1 + nested.body.nodes + (nested.gadgets.map (fun g ↦ g.body.nodes)).sum

def nestedCompletion : SourceCompletion.Certificate nestedTiming nestedFields nested
    nestedBudget.runtimeNs where
  fuel := nestedFuel
  accepted := by completion_by_parts

example : True := by
  fail_if_success
    have : SourceCompletion.check Parallel.timing Parallel.program.gadgets
        Parallel.program.witness Parallel.specFields Parallel.traversal_fuel [] [] 0
        Parallel.program.body 0 = true := by completion_by_parts
  trivial

-- The proof reads primitive timing from the machine. Keeping the old schedule
-- while increasing decode latency past its deadline must fail.
example : True := by
  fail_if_success
    have : SourceCompletion.check
        { Parallel.timing with decoderLatencyNs := 30000 } Parallel.program.gadgets
        Parallel.program.witness Parallel.specFields Parallel.traversal_fuel [] [] 0
        Parallel.program.body Parallel.budget.runtimeNs = true := by completion_by_parts
  trivial

-- A completion proof must leave independent caller obligations in place.
example : SourceCompletion.check Parallel.timing Parallel.program.gadgets
    Parallel.program.witness Parallel.specFields Parallel.traversal_fuel [] [] 0
    Parallel.program.body Parallel.budget.runtimeNs = true ∧ 1 = 1 := by
  constructor
  completion_by_parts
  rfl

#verify_clean parallelCompletion
#verify_clean nestedCompletion
end FormalRV.Examples.ScalableResourceBounds.CompletionParts
