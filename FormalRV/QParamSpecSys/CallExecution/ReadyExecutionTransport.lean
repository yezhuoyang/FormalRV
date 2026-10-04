import FormalRV.QParamSpecSys.Closed.ClosedExecutionEpoch
import FormalRV.QParamSpecSys.Composition.IdentityTransport

/-! Reuse ready local executions under injective register mapping. Only proof fields cross
equal input indices; the saved endpoint data remain direct projections. Pending syndrome records,
memory readiness and the peak bound are all preserved. -/
namespace FormalRV.QParamSpecSys.ReadyExecutionTransport
open FormalRV.System.SysProg Lifetimes IdentityTransport ClosedExecutionEpoch
set_option autoImplicit false

theorem initial_memory (mapping : Renaming) (inputs : List Key) :
    memory mapping (initial inputs) = initial (inputs.map mapping.qubit) := by
  simp [memory, initial, lease, List.map_map, Function.comp_def]

def rename {timing : SysParams} {fromEnv toEnv : String → Nat}
    {sources targets : List SysOp} {inputs : List Key} {bound : Nat}
    (mapping : Renaming) (images : List.Forall₂ (OpImage mapping fromEnv toEnv) sources targets)
    (saved : ExecutionComposition.Certificate timing fromEnv sources (initial inputs)
      (Protocol.initial []) bound) :
    ExecutionComposition.Certificate timing toEnv targets (initial (inputs.map mapping.qubit))
      (Protocol.initial []) bound where
  memoryAfter := memory mapping saved.memoryAfter
  protocolAfter := protocol mapping saved.protocolAfter
  lifetime := by rw [← initial_memory, memory_run mapping timing images, saved.lifetime]; rfl
  protocol := by
    have executed := protocol_run mapping timing images (Protocol.initial [])
    rw [saved.protocol] at executed
    exact executed
  peakBound := saved.peakBound

theorem ready {timing : SysParams} {fromEnv toEnv : String → Nat}
    {sources targets : List SysOp} {inputs : List Key} {bound period : Nat}
    (mapping : Renaming) (images : List.Forall₂ (OpImage mapping fromEnv toEnv) sources targets)
    (saved : ExecutionComposition.Certificate timing fromEnv sources (initial inputs)
      (Protocol.initial []) bound)
    (returns : ReadyBoundary inputs period bound saved.memoryAfter saved.protocolAfter) :
    ReadyBoundary (inputs.map mapping.qubit) period bound
      (rename mapping images saved).memoryAfter (rename mapping images saved).protocolAfter := by
  refine ⟨?_, ?_, returns.memoryClock, ?_, returns.peak, returns.protocolClock⟩
  · change (saved.memoryAfter.live.map (lease mapping)).map Lease.key = _
    simpa only [List.map_map, Function.comp_def, lease] using
      congrArg (List.map mapping.qubit) returns.keys
  · intro item member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    exact returns.ready original found
  · simpa only [List.length_map] using returns.sane

#verify_clean initial_memory
#verify_clean rename
#verify_clean ready
end FormalRV.QParamSpecSys.ReadyExecutionTransport
