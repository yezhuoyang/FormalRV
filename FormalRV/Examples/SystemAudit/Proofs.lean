import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Hand-authored numeric observations of actual text; the external VM supplies no premise. -/
namespace FormalRV.Examples.SystemAudit

open QParamSpecSys FormalRV.System.SysProg

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace gates_decode_frame
sys_certify_resources from "FormalRV/Examples/SystemAudit/gates_decode_frame.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 2 3650 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 2000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 0 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      2000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 2 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end gates_decode_frame

namespace prepare_release
sys_certify_resources from "FormalRV/Examples/SystemAudit/prepare_release.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 3 1100 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 1000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 3 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 0 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end prepare_release

namespace reuse
sys_certify_resources from "FormalRV/Examples/SystemAudit/reuse.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 4 2000 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 1000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 4 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 0 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end reuse

namespace overlap_preparation
sys_certify_resources from "FormalRV/Examples/SystemAudit/overlap_preparation.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 7 1500 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 1000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 4 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 0 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end overlap_preparation

namespace factory
sys_certify_resources from "FormalRV/Examples/SystemAudit/factory.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 4 6000 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 5000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 2 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      5000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 1 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end factory

namespace parallel_factories
sys_certify_resources from "FormalRV/Examples/SystemAudit/parallel_factories.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 6 6000 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 5000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 2 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      5000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 0 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end parallel_factories

namespace parallel_decoders
sys_certify_resources from "FormalRV/Examples/SystemAudit/parallel_decoders.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 2 2300 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 2000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 0 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      2000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 2 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end parallel_decoders

namespace parallel_routes
sys_certify_resources from "FormalRV/Examples/SystemAudit/parallel_routes.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 4 1200 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 1000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 0 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    4 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 4 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end parallel_routes

namespace nested_calls
sys_certify_resources from "FormalRV/Examples/SystemAudit/nested_calls.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 1 400 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 100 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 0 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    1 ≤ candidate.ledger.peak ∧
      200 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 1 ≤ candidate.ledger.peak at hd
  have hw := TextResourceAudit.retiming_work_floor certificate candidate same .gates
  change 400 ≤ 2 * TextResourceAudit.completionNs timing program.env candidate.ops at hw
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end nested_calls

namespace parallel_calls
sys_certify_resources from "FormalRV/Examples/SystemAudit/parallel_calls.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 2 100 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 100 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 0 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      100 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 2 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end parallel_calls

namespace time_units
sys_certify_resources from "FormalRV/Examples/SystemAudit/time_units.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 1 1300 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 100 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 0 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    1 ≤ candidate.ledger.peak ∧
      150 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 1 ≤ candidate.ledger.peak at hd
  have hw := TextResourceAudit.retiming_work_floor certificate candidate same .gates
  change 300 ≤ 2 * TextResourceAudit.completionNs timing program.env candidate.ops at hw
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end time_units

namespace empty_loop
sys_certify_resources from "FormalRV/Examples/SystemAudit/empty_loop.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 1 0 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 0 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 0 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    1 ≤ candidate.ledger.peak ∧
      0 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 1 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end empty_loop

namespace private_calls
sys_certify_resources from "FormalRV/Examples/SystemAudit/private_calls.sysprog"

theorem hand_observation : TextResourceAudit.Matches certificate 2 2200 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 1000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 2 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 0 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end private_calls

namespace parallel_private_calls
sys_certify_scheduled_resources from "FormalRV/Examples/SystemAudit/parallel_private_calls.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1100 := by
  decide +kernel
theorem hand_duration_floor : TextResourceAudit.durationFloor timing program.env ops = 1000 := by
  decide +kernel
theorem hand_opening_floor : TextResourceAudit.openingFloor program.env ops = 2 := by
  decide +kernel

/-- Every independently admitted retiming needs these resources; no optimality is asserted. -/
theorem every_schedule_bounds {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      1000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have hq := TextResourceAudit.retiming_opening_floor candidate same
  have hd := ProgramResourceBounds.data_qubit_floor candidate
  have ht := TextResourceAudit.retiming_duration_floor (timing := timing)
    (env := program.env) same
  rw [hand_opening_floor] at hq
  rw [hand_duration_floor] at ht
  change 0 ≤ candidate.ledger.peak at hd
  omega

#verify_clean hand_observation
#verify_clean every_schedule_bounds
end parallel_private_calls

end FormalRV.Examples.SystemAudit
