import FormalRV.QParamSpecSys.Closed.CanonicalClock
import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryClock
import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryResources

/-! Complete resource/protocol admission at a later epoch reuses the saved region execution
and its opaque caller reservations. Reindexing an exact physical trace changes only its
source evidence, so caller memory and local executions remain the same saved proof data.
-/
namespace FormalRV.QParamSpecSys.GuardedEpochResources

open FormalRV.System.SysProg Materialize SystemInstrumentPaths SystemInstrumentTrace
open GuardedBoundaryAssembly
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat}
  {factories : List VerifiedResources.FactoryFootprint} {trace : List Event}
  {source : Block timing env (VerifiedResources.factoryDemand factories) trace}
  {width bound finish : Nat} {supply : MachineContract.Supply}

theorem operations (saved : Block timing env (VerifiedResources.factoryDemand factories) trace)
    (delta : Nat) : (GuardedBoundaryClock.block saved delta).ops =
      saved.ops.map (ClockTranslation.operation env delta) := by
  simp only [Block.ops, GuardedBoundaryClock.groups, List.flatMap_map,
    ClockTranslation.group, List.map_flatMap]

theorem certified
    (admission : Admission source (VerifiedResources.dataInputs width) supply bound finish)
    (state : LocalImplementation timing env
      (Lifetimes.initial (VerifiedResources.dataInputs width)) (Protocol.initial []) bound trace)
    (supported : state.ops.all (VerifiedResources.supported env) = true)
    (factoriesFit : state.ops.all (VerifiedResources.factoryFits timing env factories) = true)
    (timed : state.ops.all (MachineContract.timed timing env) = true)
    (closed : VerifiedResources.closed state.execution.memoryAfter = true)
    (complete : Protocol.complete state.execution.protocolAfter = true) (delta : Nat) :
    ∃ checked : VerifiedResources.Certificate timing env supply factories width
        (asProgram (GuardedBoundaryClock.block source delta).ops),
      checked.ops = (GuardedBoundaryClock.block source delta).ops ∧
      AuthoredResourceSpec.Budget.check ⟨bound, finish + delta⟩ checked = true := by
  apply (GuardedBoundaryClock.admission admission delta).certified_block
    (CanonicalClock.state state delta)
  · simpa only [CanonicalClock.state, List.all_map, Function.comp_def] using supported
  · simpa only [CanonicalClock.state, List.all_map, Function.comp_def] using factoriesFit
  · simpa only [CanonicalClock.state, List.all_map, Function.comp_def] using timed
  · exact (CanonicalClock.closed state.execution delta).trans closed
  · exact (CanonicalClock.complete state.execution delta).trans complete

def reindex (saved : Block timing env (VerifiedResources.factoryDemand factories) trace)
    {target : List Event} (exact : Reifies target saved.ops) :
    Block timing env (VerifiedResources.factoryDemand factories) target where
  entries := saved.entries
  reifies := by simpa only [Block.ops, Block.groups, List.flatMap_map] using exact

def admission_reindex
    (saved : Admission source (VerifiedResources.dataInputs width) supply bound finish)
    {target : List Event} (exact : Reifies target source.ops) :
    Admission (reindex source exact) (VerifiedResources.dataInputs width) supply bound finish where
  memory := saved.memory
  peak := saved.peak
  qubits := saved.qubits
  services := saved.services
  windows := saved.windows

#verify_clean operations
#verify_clean certified
#verify_clean reindex
#verify_clean admission_reindex

end FormalRV.QParamSpecSys.GuardedEpochResources
