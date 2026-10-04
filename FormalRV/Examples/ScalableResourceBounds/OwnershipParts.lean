import FormalRV.QParamSpecSys.SourceChecks.OwnershipAssembly
import FormalRV.Examples.ScalableResourceBounds.CompletionParts

namespace FormalRV.Examples.ScalableResourceBounds.OwnershipParts
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def parallelOwnership : SourceOwnership.Certificate Parallel.timing Parallel.program := by
  ownership_by_parts

def nestedOwnership : SourceOwnership.Certificate CompletionParts.nestedTiming
    CompletionParts.nested := by ownership_by_parts

sys_def_shared disjoint from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
def disjointTiming := (HeaderTiming.read disjoint.header).get (by decide +kernel)
def disjointOwnership : SourceOwnership.Certificate disjointTiming disjoint := by
  ownership_by_parts

theorem disjoint_regions_exact : disjointOwnership.regions =
    ((SourceOwnership.certify 100 disjointTiming disjoint).get (by decide +kernel)).regions := by
  decide +kernel

theorem nested_regions_exact : nestedOwnership.regions =
    ((SourceOwnership.certify 100 CompletionParts.nestedTiming CompletionParts.nested).get
      (by decide +kernel)).regions := by decide +kernel

-- The primitive H gates at 0 and 500 ns do not overlap. Their 1000 ns
-- opaque call spans do, so sharing data[0] must still be refused.
def sharedData :=
  { disjoint with
    body := .seq (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩)
      (.call "pulse" [.lit 0] ⟨.lit 500, .ns⟩) }

example : True := by
  fail_if_success
    have : SourceOwnership.Certificate disjointTiming sharedData := by ownership_by_parts
  trivial

-- A duplicate concurrent invocation must not be mistaken for a primitive-only scope.
example : True := by
  fail_if_success
    have : SourceOwnership.Certificate Parallel.timing
        { Parallel.program with body := .seq Parallel.program.body Parallel.program.body } := by
      ownership_by_parts
  trivial

#verify_clean parallelOwnership
#verify_clean nestedOwnership
#verify_clean disjointOwnership
#verify_clean disjoint_regions_exact
#verify_clean nested_regions_exact
#verify_clean sharedData
end FormalRV.Examples.ScalableResourceBounds.OwnershipParts
