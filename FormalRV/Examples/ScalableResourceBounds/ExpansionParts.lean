import FormalRV.QParamSpecSys.SourceChecks.OwnershipAssembly
import FormalRV.Examples.ScalableResourceBounds.CompletionParts

/-! Reflected traces retain a checked derivation from every actual source occurrence.
The assembler uses the ownership traversal's existing expansion constructors. -/
namespace FormalRV.Examples.ScalableResourceBounds.ExpansionParts
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

theorem parallel_source : Materialize.Expands Parallel.program.gadgets
    Parallel.program.witness [] [] 0 Parallel.program.body Parallel.ops := by
  source_expands_by_parts Parallel.timing

sys_trace nestedOps := Materialize.materialize CompletionParts.nestedFuel
  CompletionParts.nested.witness CompletionParts.nested.gadgets CompletionParts.nested.body

theorem nested_source : Materialize.Expands CompletionParts.nested.gadgets
    CompletionParts.nested.witness [] [] 0 CompletionParts.nested.body nestedOps := by
  source_expands_by_parts CompletionParts.nestedTiming

def constructed : {ops : List SysOp // Materialize.Expands CompletionParts.nested.gadgets
    CompletionParts.nested.witness [] [] 0 CompletionParts.nested.body ops} := by
  source_trace_by_parts CompletionParts.nestedTiming

theorem constructed_exact : constructed.val = nestedOps := by decide +kernel

-- Omitting a single operation must not receive an exact source certificate.
example : True := by
  fail_if_success
    have : Materialize.Expands Parallel.program.gadgets Parallel.program.witness [] [] 0
        Parallel.program.body (Parallel.ops.drop 1) := by
      source_expands_by_parts Parallel.timing
  trivial

-- Keep unrelated caller obligations pending.
example : Materialize.Expands CompletionParts.nested.gadgets CompletionParts.nested.witness
    [] [] 0 CompletionParts.nested.body nestedOps ∧ 1 = 1 := by
  constructor
  source_expands_by_parts CompletionParts.nestedTiming
  rfl

#verify_clean parallel_source
#verify_clean nested_source
#verify_clean constructed
#verify_clean constructed_exact
end FormalRV.Examples.ScalableResourceBounds.ExpansionParts
