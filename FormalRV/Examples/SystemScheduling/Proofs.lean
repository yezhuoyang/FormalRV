import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds

/-! Actual compiler output, independently checked against hand-calculated observations.
The VM is an external audit; no VM result is an assumption of any Lean theorem. -/
namespace FormalRV.Examples.SystemScheduling
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace parallel_gates
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/parallel_gates.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 200 := by
  decide +kernel
#verify_clean hand_observation
end parallel_gates

namespace gate_capacity
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/gate_capacity.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 400 := by
  decide +kernel
#verify_clean hand_observation
end gate_capacity

namespace dependency_chain
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/dependency_chain.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 200 := by
  decide +kernel
#verify_clean hand_observation
end dependency_chain

namespace parallel_preparation
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/parallel_preparation.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1100 := by
  decide +kernel
#verify_clean hand_observation
end parallel_preparation

namespace preparation_bandwidth
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/preparation_bandwidth.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 2100 := by
  decide +kernel
#verify_clean hand_observation
end preparation_bandwidth

namespace live_qubit_capacity
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/live_qubit_capacity.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 2200 := by
  decide +kernel
#verify_clean hand_observation
end live_qubit_capacity

namespace parallel_routing
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/parallel_routing.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1200 := by
  decide +kernel
#verify_clean hand_observation
end parallel_routing

namespace routing_bandwidth
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/routing_bandwidth.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 2200 := by
  decide +kernel
#verify_clean hand_observation
end routing_bandwidth

namespace parallel_readout
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/parallel_readout.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 2300 := by
  decide +kernel
#verify_clean hand_observation
end parallel_readout

namespace decoder_capacity
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/decoder_capacity.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 4300 := by
  decide +kernel
#verify_clean hand_observation
end decoder_capacity

namespace classical_bandwidth
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/classical_bandwidth.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 2600 := by
  decide +kernel
#verify_clean hand_observation
end classical_bandwidth

namespace parallel_magic
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/parallel_magic.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 6000 := by
  decide +kernel
#verify_clean hand_observation
end parallel_magic

namespace factory_capacity
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/factory_capacity.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 11000 := by
  decide +kernel
#verify_clean hand_observation
end factory_capacity

namespace disjoint_calls
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/disjoint_calls.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1000 := by
  decide +kernel
#verify_clean hand_observation
end disjoint_calls

namespace shared_call_exclusion
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/shared_call_exclusion.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 1 2000 := by
  decide +kernel
#verify_clean hand_observation
end shared_call_exclusion

namespace private_calls
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/private_calls.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1100 := by
  decide +kernel
#verify_clean hand_observation
end private_calls

namespace private_call_capacity
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/private_call_capacity.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 2200 := by
  decide +kernel
#verify_clean hand_observation
end private_call_capacity

namespace bounded_loop
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/bounded_loop.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 200 := by
  decide +kernel
#verify_clean hand_observation
end bounded_loop

namespace compiled_prepare_two
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/compiled_prepare_two.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1100 := by
  decide +kernel
#verify_clean hand_observation
end compiled_prepare_two

namespace compiled_prepare_five
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/compiled_prepare_five.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 1300 := by
  decide +kernel
#verify_clean hand_observation
end compiled_prepare_five

namespace compiled_prepare_two
open SourceScheduleBounds

def criticalIds : List (Fin raw.length) := [⟨0, by decide +kernel⟩, ⟨1, by decide +kernel⟩]

theorem source_path : Path program.env raw criticalIds := by
  apply Path.cons
  · exact ⟨by decide +kernel, (.anc, 0), by decide +kernel, by decide +kernel⟩
  · exact Path.single _

theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (retimed : Retiming program.env raw) (realized : candidate.ops = retimed.ops) :
    1100 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have legal := candidate.lifetime
  rw [realized] at legal
  have bound := path_lower retimed legal source_path
  have amount : cost timing program.env raw criticalIds = 1100 := by decide +kernel
  simpa only [amount, ← realized] using bound

#verify_clean source_path
#verify_clean every_schedule_lower
end compiled_prepare_two

namespace dependency_chain
open SourceScheduleBounds

def criticalIds : List (Fin raw.length) := [⟨0, by decide +kernel⟩, ⟨2, by decide +kernel⟩]

theorem source_path : Path program.env raw criticalIds := by
  apply Path.cons
  · exact ⟨by decide +kernel, (.data, 0), by decide +kernel, by decide +kernel⟩
  · exact Path.single _

theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (retimed : Retiming program.env raw) (realized : candidate.ops = retimed.ops) :
    200 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have legal := candidate.lifetime
  rw [realized] at legal
  have bound := path_lower retimed legal source_path
  have amount : cost timing program.env raw criticalIds = 200 := by decide +kernel
  simpa only [amount, ← realized] using bound

#verify_clean source_path
#verify_clean every_schedule_lower
end dependency_chain

namespace parallel_routing
open SourceScheduleBounds

def criticalIds : List (Fin raw.length) := [⟨0, by decide +kernel⟩, ⟨2, by decide +kernel⟩]

theorem source_path : Path program.env raw criticalIds := by
  apply Path.cons
  · exact ⟨by decide +kernel, (.data, 0), by decide +kernel, by decide +kernel⟩
  · exact Path.single _

theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (retimed : Retiming program.env raw) (realized : candidate.ops = retimed.ops) :
    1200 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have legal := candidate.lifetime
  rw [realized] at legal
  have bound := path_lower retimed legal source_path
  have amount : cost timing program.env raw criticalIds = 1200 := by decide +kernel
  simpa only [amount, ← realized] using bound

#verify_clean source_path
#verify_clean every_schedule_lower
end parallel_routing

namespace parallel_gates
theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    200 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have work := ProgramResourceBounds.every_schedule_work_floor ops candidate same .gates
    (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env factories .gates ops = 400 := by
    decide +kernel
  rw [amount] at work
  change 400 ≤ 2 * _ at work
  omega
#verify_clean every_schedule_lower
end parallel_gates

namespace gate_capacity
theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    400 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have work := ProgramResourceBounds.every_schedule_work_floor ops candidate same .gates
    (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env factories .gates ops = 400 := by
    decide +kernel
  rw [amount] at work
  change 400 ≤ 1 * _ at work
  omega
#verify_clean every_schedule_lower
end gate_capacity

namespace bounded_loop
theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    200 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have work := ProgramResourceBounds.every_schedule_work_floor ops candidate same .gates
    (TextResourceAudit.completionNs timing program.env candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have amount : ProgramResourceBounds.work timing program.env factories .gates ops = 400 := by
    decide +kernel
  rw [amount] at work
  change 400 ≤ 2 * _ at work
  omega
#verify_clean every_schedule_lower
end bounded_loop


namespace returned_preparation
sys_certify_scheduled_resources
  from "FormalRV/Examples/SystemScheduling/returned_preparation.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 1100 := by
  decide +kernel
#verify_clean hand_observation
open SourceScheduleBounds
def criticalIds : List (Fin raw.length) := [⟨0, by decide +kernel⟩, ⟨2, by decide +kernel⟩]
theorem source_path : Path program.env raw criticalIds := by
  apply Path.cons
  · exact ⟨by decide +kernel, (.anc, 0), by decide +kernel, by decide +kernel⟩
  exact Path.single _

theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (retimed : Retiming program.env raw) (realized : candidate.ops = retimed.ops) :
    1100 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have legal := candidate.lifetime
  rw [realized] at legal
  have bound := path_lower retimed legal source_path
  have amount : cost timing program.env raw criticalIds = 1100 := by decide +kernel
  simpa only [amount, ← realized] using bound
#verify_clean source_path
#verify_clean every_schedule_lower
end returned_preparation

namespace returned_capacity
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/returned_capacity.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 1 2200 := by
  decide +kernel
#verify_clean hand_observation
end returned_capacity

namespace returned_magic
sys_certify_scheduled_resources from "FormalRV/Examples/SystemScheduling/returned_magic.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 6100 := by
  decide +kernel
#verify_clean hand_observation
open SourceScheduleBounds
def criticalIds : List (Fin raw.length) :=
  [⟨0, by decide +kernel⟩, ⟨1, by decide +kernel⟩, ⟨6, by decide +kernel⟩]
theorem source_path : Path program.env raw criticalIds := by
  apply Path.cons
  · exact ⟨by decide +kernel, (.anc, 0), by decide +kernel, by decide +kernel⟩
  apply Path.cons
  · exact ⟨by decide +kernel, (.anc, 0), by decide +kernel, by decide +kernel⟩
  exact Path.single _

theorem every_schedule_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (retimed : Retiming program.env raw) (realized : candidate.ops = retimed.ops) :
    6100 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have legal := candidate.lifetime
  rw [realized] at legal
  have bound := path_lower retimed legal source_path
  have amount : cost timing program.env raw criticalIds = 6100 := by decide +kernel
  simpa only [amount, ← realized] using bound
#verify_clean source_path
#verify_clean every_schedule_lower
end returned_magic
namespace recycled_private_parallel
sys_certify_scheduled_resources from
  "FormalRV/Examples/SystemScheduling/recycled_private_parallel.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 2000 := by
  decide +kernel

#verify_clean hand_observation
end recycled_private_parallel

namespace recycled_private_capacity
sys_certify_scheduled_resources from
  "FormalRV/Examples/SystemScheduling/recycled_private_capacity.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 1 4000 := by
  decide +kernel

#verify_clean hand_observation
end recycled_private_capacity

namespace nested_recycled_private
sys_certify_scheduled_resources from
  "FormalRV/Examples/SystemScheduling/nested_recycled_private.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 4000 := by
  decide +kernel

#verify_clean hand_observation
end nested_recycled_private

end FormalRV.Examples.SystemScheduling
