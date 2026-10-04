import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.CallLeases.CallMemoryRefinement

namespace FormalRV.Examples.CallMemory
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace borrowed_private
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/borrowed_private.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 2000 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 4 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 4 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "mixed" [.lit 0, .lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)

def storage := (CallLifetimeContract.certify timing program.env specFields "mixed"
  sourceCall.services.group.reservation.startNs sourceCall.services.group.reservation.finishNs
  sourceCall.ops).get (by decide +kernel)

theorem private_bound_at_prefix {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front
      (Lifetimes.initial (CallLifetimeContract.borrowed program.env
        (CallLifetimeContract.ordered program.env sourceCall.ops))) = some middle) :
    (CallLifetimeContract.retained (CallLifetimeContract.borrowed program.env
      (CallLifetimeContract.ordered program.env sourceCall.ops)) middle).length ≤ 1 := by
  have bound := CallBorrowedPreservation.private_at_prefix storage partition ran
  have count : storage.budget.qubits - (CallLifetimeContract.borrowed program.env
      (CallLifetimeContract.ordered program.env sourceCall.ops)).length = 1 := by decide +kernel
  rw [count] at bound
  exact bound

def rightCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "mixed" [.lit 1, .lit 1] ⟨.lit 1000, .ns⟩).get (by decide +kernel)

def rightStorage := (CallLifetimeContract.certify timing program.env specFields "mixed"
  rightCall.services.group.reservation.startNs rightCall.services.group.reservation.finishNs
  rightCall.ops).get (by decide +kernel)

def leftOps := (CallLifetimeContract.ordered program.env sourceCall.ops).take 2
def rightOps := (CallLifetimeContract.ordered program.env rightCall.ops).take 2

def leftInitial := Lifetimes.initial (SourceServices.localInputs program.env sourceCall.ops)
def rightInitial := Lifetimes.initial (SourceServices.localInputs program.env rightCall.ops)
def leftLocal := (Lifetimes.run timing program.env leftOps leftInitial).get (by decide +kernel)
def rightLocal := (Lifetimes.run timing program.env rightOps rightInitial).get (by decide +kernel)

def leftMemory := (QParamSpecSys.CallMemory.certify timing program.env
  (sourceCall.ops.map QParamSpecSys.CallMemory.Action.primitive)
  (SourceServices.localInputs program.env sourceCall.ops)).get (by decide +kernel)
def rightMemory := (QParamSpecSys.CallMemory.certify timing program.env
  (rightCall.ops.map QParamSpecSys.CallMemory.Action.primitive)
  (SourceServices.localInputs program.env rightCall.ops)).get (by decide +kernel)

def leftSnapshot := CallMemoryRefinement.of_local_prefix 0 storage leftMemory
  (by decide +kernel) (List.take_append_drop 2 _).symm
  (show Lifetimes.run timing program.env leftOps leftInitial = some leftLocal by decide +kernel)
def rightSnapshot := CallMemoryRefinement.of_local_prefix 1 rightStorage rightMemory
  (by decide +kernel) (List.take_append_drop 2 _).symm
  (show Lifetimes.run timing program.env rightOps rightInitial = some rightLocal by decide +kernel)

def reservedState := (QParamSpecSys.CallMemory.run timing program.env
  ((QParamSpecSys.CallMemory.events program.env source_services.block.actions).take 2)
  (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs 2))).get (by decide +kernel)
def globalInitial := Lifetimes.initial (VerifiedResources.dataInputs 2)

theorem local_snapshot_observation : leftSnapshot.summary.privateSlots = 1 ∧
    rightSnapshot.summary.privateSlots = 1 ∧
    QParamSpecSys.CallMemory.demand reservedState = 4 := by decide +kernel

theorem any_chronological_interleaving {out : List SysOp}
    (weave : LifetimeInterleaving.Weave leftOps rightOps out)
    (chronological : LifetimeInterleaving.chronological program.env out globalInitial.lastStart) :
    ∃ result, Lifetimes.run timing program.env out globalInitial = some result ∧
      Nonempty (CallMemoryRefinement.Snapshot reservedState result) ∧ result.peak ≤ 4 := by
  have leftCover : LifetimeInterleaving.covers program.env
      leftSnapshot.summary.footprint leftOps := by
    unfold LifetimeInterleaving.covers
    decide +kernel
  have rightCover : LifetimeInterleaving.covers program.env
      rightSnapshot.summary.footprint rightOps := by
    unfold LifetimeInterleaving.covers
    decide +kernel
  obtain ⟨result, ran, snapshot, bound⟩ := CallMemoryRefinement.run_two
    leftSnapshot rightSnapshot reservedState (by decide +kernel) (by decide +kernel)
    (show Lifetimes.run timing program.env leftOps leftInitial = some leftLocal by decide +kernel)
    (show Lifetimes.run timing program.env rightOps rightInitial = some rightLocal by
      decide +kernel)
    leftCover rightCover (by rw [List.disjoint_left]; decide +kernel)
    (by decide +kernel) weave chronological
  refine ⟨result, ran, snapshot, ?_⟩
  have numeric : max globalInitial.peak (QParamSpecSys.CallMemory.demand reservedState) = 4 := by
    decide +kernel
  exact numeric ▸ bound

theorem actual_interleaving_exists :
    ∃ result, Lifetimes.run timing program.env (leftOps ++ rightOps) globalInitial = some result ∧
      Nonempty (CallMemoryRefinement.Snapshot reservedState result) ∧ result.peak ≤ 4 := by
  apply any_chronological_interleaving
  · exact .left _ (.left _ (.right _ (.right _ .nil)))
  · decide +kernel

def boundaryResult := (Lifetimes.run timing program.env (leftOps ++ rightOps)
  globalInitial).get (by decide +kernel)

theorem boundary_peak : boundaryResult.peak = 4 := by decide +kernel

theorem larger_than_printed_physical_peak :
    certificate.execution.region.ledger.peak < boundaryResult.peak := by decide +kernel

#verify_clean boundary_peak
#verify_clean larger_than_printed_physical_peak
theorem snapshot_fits_source_machine {physical : Lifetimes.Ledger}
    (snapshot : CallMemoryRefinement.Snapshot reservedState physical) :
    physical.live.length ≤ supply.qubits ∧
      physical.live.length ≤ source_services.budget.qubits := by
  apply CallMemoryRefinement.source_machine_bound source_services
    (List.take_append_drop 2 _).symm _ snapshot
  decide +kernel

#verify_clean snapshot_fits_source_machine
#verify_clean local_snapshot_observation
#verify_clean any_chronological_interleaving
#verify_clean actual_interleaving_exists
#verify_clean private_bound_at_prefix
end borrowed_private

namespace borrowed_private_reverse
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/borrowed_private_reverse.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 2000 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 4 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 4 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
end borrowed_private_reverse

namespace overlap
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/overlap.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 2000 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 4 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 4 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
end overlap

namespace touching
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/touching.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 3000 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 2 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 2 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
end touching

namespace reverse_touching
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/reverse_touching.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 3000 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 2 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 2 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
end reverse_touching

namespace outside
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/outside.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 4000 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 6 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 6 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
end outside

namespace borrowed
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/borrowed.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 600 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 2 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 2 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
end borrowed

namespace nested
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/nested.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 2000 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 4 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 4 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
end nested

namespace loop
sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/loop.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 3000 := by
  decide +kernel

theorem memory_observation : source_services.memory.final.peak = 4 := by
  decide +kernel

theorem every_prefix {front rest : List QParamSpecSys.CallMemory.Event}
    (partition : QParamSpecSys.CallMemory.events program.env source_services.block.actions =
      front ++ rest) :
    ∃ middle, QParamSpecSys.CallMemory.run timing program.env front
      (QParamSpecSys.CallMemory.initial (VerifiedResources.dataInputs
        (source_services.totals.data.eval program.env))) = some middle ∧
      QParamSpecSys.CallMemory.demand middle ≤ 4 := by
  obtain ⟨middle, ran, bound⟩ := source_services.memory.prefix_exists partition
  exact ⟨middle, ran, memory_observation ▸ bound⟩

#verify_clean hand_observation
#verify_clean memory_observation
#verify_clean every_prefix
end loop

namespace Controls
open overlap

def admitted (fs : List (String × Nat)) (m : MachineContract.Supply)
    (file : FormalRV.QParamSys.Parser.SysFile) :=
  (SourceServices.certify 64 timing (VerifiedResources.factoryDemand factories) fs m file).isSome

def replaceField (fs : List (String × Nat)) (key : String) (value : Nat) :=
  fs.map (fun entry ↦ if entry.1 == key then (key, value) else entry)

def smallSupply : MachineContract.Supply := {supply with qubits := 2}

theorem physical_peak_is_only_two : certificate.execution.region.ledger.peak = 2 := by
  decide +kernel

theorem overlap_capacity_refused : admitted specFields smallSupply program = false := by
  decide +kernel

theorem program_budget_refused :
    admitted (replaceField specFields "peak_qubits_max" 2) supply program = false := by
  decide +kernel

theorem nested_budget_refused :
    admitted (replaceField nested.specFields "outer_peak_qubits_max" 2)
      nested.supply nested.program = false := by decide +kernel

#verify_clean physical_peak_is_only_two
#verify_clean overlap_capacity_refused
#verify_clean program_budget_refused
#verify_clean nested_budget_refused
end Controls
end FormalRV.Examples.CallMemory
