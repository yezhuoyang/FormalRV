import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Source.Surface25Trace
import FormalRV.QParamSpecSys.CallMemoryAssembly

/-! Canonical primitive-memory admission for all 5209 operations in the checked distance-25
source expansion. This saved component can be imported by later storage/service proofs.
Opaque call reservations, service admission and upstream QEC correctness remain separate. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25Memory
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000
set_option sys.memoryAssembly.segmentEvents 1
set_option sys.memoryAssembly.diagnostics true
set_option sys.memoryAssembly.progressFile
  "compiler/_scratch/resource-review/surface25-memory-public-stage.txt"

def actions := Surface25Trace.ops.map CallMemory.Action.primitive
def totals := program.totals.get (by decide +kernel)
def inputs := VerifiedResources.dataInputs (totals.data.eval program.env)
def memory : CallMemory.Certificate timing program.env actions inputs := by call_memory_by_parts

theorem exact_peak : memory.final.peak = 1133 := by decide +kernel

theorem exact_returns : memory.final.outside.live.map Lifetimes.Lease.key = inputs := by
  decide +kernel

theorem every_prefix {front rest : List CallMemory.Event}
    (partition : CallMemory.events program.env actions = front ++ rest) :
    ∃ middle, CallMemory.run timing program.env front (CallMemory.initial inputs) = some middle ∧
      CallMemory.demand middle ≤ 1133 := by
  simpa only [exact_peak] using memory.prefix_exists partition

#verify_clean memory
#verify_clean exact_peak
#verify_clean exact_returns
#verify_clean every_prefix
end FormalRV.Audit.SystemPaperInputs.Surface25Memory
