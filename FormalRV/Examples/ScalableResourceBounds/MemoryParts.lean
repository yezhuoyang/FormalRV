import FormalRV.QParamSpecSys.CallMemory.CallMemoryAssembly
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory
import FormalRV.Examples.ScalableResourceBounds.LoopChunks
import FormalRV.Examples.ScalableResourceBounds.Parallel

/-! Exact agreement with existing full resource certificates, followed by small boundary tests.
The hand-written summaries below test memory admission only; actual gadget implementations
must additionally provide the source, service, lifetime, and return proofs in SourceServices. -/
namespace FormalRV.Examples.ScalableResourceBounds.MemoryParts
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def loopMemory : CallMemory.Certificate LoopChunks.timing LoopChunks.program.env
    LoopChunks.source_services.block.actions [(Reg.data, 0)] := by call_memory_by_parts

theorem loop_exact : loopMemory.final = LoopChunks.source_services.memory.final := by
  decide +kernel

theorem loop_checker_exact : CallMemory.certify LoopChunks.timing LoopChunks.program.env
    LoopChunks.source_services.block.actions [(Reg.data, 0)] = some loopMemory :=
  CallMemoryAssembly.certify_eq loopMemory

def parallelMemory : CallMemory.Certificate Parallel.timing Parallel.program.env
    Parallel.source_services.block.actions
    (VerifiedResources.dataInputs 9) := by call_memory_by_parts

theorem parallel_exact : parallelMemory.final = Parallel.source_services.memory.final := by
  decide +kernel

def primitiveMemory : CallMemory.Certificate Parallel.timing Parallel.program.env
    (Parallel.ops.map CallMemory.Action.primitive) (VerifiedResources.dataInputs 9) := by
  call_memory_by_parts

theorem primitive_exact : primitiveMemory.final.outside = Parallel.ledger := by decide +kernel

-- A primitive gadget needs one lifetime proof; canonical call memory reuses it exactly.
def reusedPrimitiveMemory : CallMemory.Certificate Parallel.timing Parallel.program.env
    (Parallel.ops.map CallMemory.Action.primitive) (VerifiedResources.dataInputs 9) :=
  PrimitiveCallMemory.certificate (ops := Parallel.ops) (by decide +kernel)
    Parallel.lifetime_checked (VerifiedResources.dataInputs_unique 9)

theorem primitive_reuse_exact : reusedPrimitiveMemory.final = primitiveMemory.final := by
  decide +kernel

-- Longer preparation keeps the physical ancilla unavailable at the scheduled first gate.
def slowerPreparation : SysParams := { Parallel.timing with resetNs := 251 }

example : True := by
  fail_if_success
    have : CallMemory.Certificate slowerPreparation Parallel.program.env
        (Parallel.ops.map CallMemory.Action.primitive) (VerifiedResources.dataInputs 9) := by
      call_memory_by_parts
  trivial

def timing : SysParams := ⟨137, 281, 619, 1301, 947, 2459, 7013, 19⟩
def env : String → Nat := fun _ ↦ 0
def pulse (start finish q privateKey slots : Nat) : CallMemory.Action :=
  .call ⟨start, finish, [(.data, q)],
    (List.range slots).map (fun i ↦ (.anc, privateKey + i)), slots, []⟩

-- A frame spanning the 32-event boundary must still lock its full borrowed footprint.
def spanning : List CallMemory.Action :=
  [pulse 0 1000 0 0 2] ++
    (List.range 40).map (fun i ↦ pulse (10 * i) (10 * i + 5) 1 2 3)

def spanningMemory : CallMemory.Certificate timing env spanning [(.data, 0), (.data, 1)] := by
  call_memory_by_parts

theorem spanning_peak : spanningMemory.final.peak = 7 ∧ spanningMemory.final.frames = [] := by
  decide +kernel

-- Every event may be checked separately without dropping the long-lived borrowed lock.
set_option sys.memoryAssembly.segmentEvents 1 in
def singleEventMemory : CallMemory.Certificate timing env spanning [(.data, 0), (.data, 1)] := by
  call_memory_by_parts

theorem segment_size_independent : singleEventMemory.final = spanningMemory.final := by
  decide +kernel

def boundaryReuse : List CallMemory.Action :=
  [pulse 0 1000 0 0 2, pulse 1000 1500 0 0 3]

def boundaryMemory : CallMemory.Certificate timing env boundaryReuse [(.data, 0)] := by
  call_memory_by_parts

theorem boundary_peak : boundaryMemory.final.peak = 4 := by decide +kernel

-- Overlap of the same borrowed qubit, including across proof segments, is rejected.
example : True := by
  fail_if_success
    have : CallMemory.Certificate timing env (spanning ++ [pulse 500 600 0 10 1])
        [(.data, 0), (.data, 1)] := by call_memory_by_parts
  trivial

-- Duplicate inputs cannot inflate a valid memory certificate.
example : True := by
  fail_if_success
    have : CallMemory.Certificate timing env [] [(.data, 0), (.data, 0)] := by
      call_memory_by_parts
  trivial

#verify_clean loopMemory
#verify_clean loop_exact
#verify_clean loop_checker_exact
#verify_clean parallelMemory
#verify_clean parallel_exact
#verify_clean primitiveMemory
#verify_clean primitive_exact
#verify_clean reusedPrimitiveMemory
#verify_clean primitive_reuse_exact
#verify_clean slowerPreparation
#verify_clean pulse
#verify_clean spanning
#verify_clean boundaryReuse
#verify_clean spanningMemory
#verify_clean spanning_peak
#verify_clean singleEventMemory
#verify_clean segment_size_independent
#verify_clean boundaryMemory
#verify_clean boundary_peak
end FormalRV.Examples.ScalableResourceBounds.MemoryParts
