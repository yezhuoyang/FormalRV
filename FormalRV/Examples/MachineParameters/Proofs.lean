import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.Services.BandwidthVolume

namespace FormalRV.Examples.MachineParameters
open QParamSpecSys FormalRV.System.SysProg
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace qubit_capacity
sys_certify_resources from "FormalRV/Examples/MachineParameters/qubit_capacity.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 100 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end qubit_capacity

namespace gate_slots
sys_certify_resources from "FormalRV/Examples/MachineParameters/gate_slots.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 100 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end gate_slots

namespace factory_slots
sys_certify_resources from "FormalRV/Examples/MachineParameters/factory_slots.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 6 6000 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end factory_slots

namespace decoder_slots
sys_certify_resources from "FormalRV/Examples/MachineParameters/decoder_slots.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 3000 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end decoder_slots

namespace classical_fractional
sys_certify_resources from "FormalRV/Examples/MachineParameters/classical_fractional.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 3 4500 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .classical)).sum = 6 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .classical
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 2 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 6000 ≤ 2 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .classical finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end classical_fractional

namespace classical_submicrosecond
sys_certify_resources from "FormalRV/Examples/MachineParameters/classical_submicrosecond.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 2500 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .classical)).sum = 4 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .classical
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 4 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 4000 ≤ 4 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .classical finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end classical_submicrosecond

namespace classical_overlap
sys_certify_resources from "FormalRV/Examples/MachineParameters/classical_overlap.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 4 6000 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .classical)).sum = 8 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .classical
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 3 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 8000 ≤ 3 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .classical finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end classical_overlap

namespace classical_adjacent
sys_certify_resources from "FormalRV/Examples/MachineParameters/classical_adjacent.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 6 9000 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .classical)).sum = 12 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .classical
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 2 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 12000 ≤ 2 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .classical finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end classical_adjacent

namespace routing_fractional
sys_certify_resources from "FormalRV/Examples/MachineParameters/routing_fractional.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 3 1500 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .routing)).sum = 3 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .routing
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 2 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 3000 ≤ 2 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .routing finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end routing_fractional

namespace routing_submicrosecond
sys_certify_resources from "FormalRV/Examples/MachineParameters/routing_submicrosecond.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 500 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .routing)).sum = 2 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .routing
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 4 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 2000 ≤ 4 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .routing finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end routing_submicrosecond

namespace routing_overlap
sys_certify_resources from "FormalRV/Examples/MachineParameters/routing_overlap.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 5 2000 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .routing)).sum = 5 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .routing
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 4 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 5000 ≤ 4 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .routing finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end routing_overlap

namespace routing_adjacent
sys_certify_resources from "FormalRV/Examples/MachineParameters/routing_adjacent.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 6 3000 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .routing)).sum = 6 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .routing
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 2 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 6000 ≤ 2 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .routing finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end routing_adjacent

namespace ancilla_fractional
sys_certify_resources from "FormalRV/Examples/MachineParameters/ancilla_fractional.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 3 1500 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .ancilla)).sum = 3 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .ancilla
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 2 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 3000 ≤ 2 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .ancilla finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end ancilla_fractional

namespace ancilla_submicrosecond
sys_certify_resources from "FormalRV/Examples/MachineParameters/ancilla_submicrosecond.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 500 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .ancilla)).sum = 2 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .ancilla
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 4 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 2000 ≤ 4 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .ancilla finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end ancilla_submicrosecond

namespace ancilla_overlap
sys_certify_resources from "FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 4 2000 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .ancilla)).sum = 4 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .ancilla
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 3 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 4000 ≤ 3 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .ancilla finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end ancilla_overlap

namespace ancilla_adjacent
sys_certify_resources from "FormalRV/Examples/MachineParameters/ancilla_adjacent.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 3 3000 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .ancilla)).sum = 6 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .ancilla
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 2 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 6000 ≤ 2 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .ancilla finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end ancilla_adjacent

namespace classical_decode_batch
sys_certify_resources from "FormalRV/Examples/MachineParameters/classical_decode_batch.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 5 6500 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval

theorem hand_volume :
    (ops.map (MachineContract.transferUnits program.env .classical)).sum = 10 := by
  decide +kernel

theorem hand_bandwidth_peak :
    Laws.peakSpec (MachineContract.weight timing program.env .classical
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) = 4 := by
  decide +kernel

/-- Every legal reordering/retiming of these payloads needs this much service time. -/
theorem every_schedule_volume_bound {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories
      (totals.data.eval program.env) body)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops)
    (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows timing program.env candidate.ops,
      window.2.1 ≤ finish) : 10000 ≤ 4 * finish := by
  have bound := MachineContract.every_schedule_transfer_floor ops candidate same
    .classical finish ends
  rw [hand_volume] at bound
  exact bound

#verify_clean hand_volume
#verify_clean hand_bandwidth_peak
#verify_clean every_schedule_volume_bound
end classical_decode_batch

namespace gate1_latency
sys_certify_resources from "FormalRV/Examples/MachineParameters/gate1_latency.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 1 274 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end gate1_latency

namespace gate2_latency
sys_certify_resources from "FormalRV/Examples/MachineParameters/gate2_latency.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 1330 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end gate2_latency

namespace measure_latency
sys_certify_resources from "FormalRV/Examples/MachineParameters/measure_latency.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 1 2750 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end measure_latency

namespace ancilla_latency
sys_certify_resources from "FormalRV/Examples/MachineParameters/ancilla_latency.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 1 1350 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end ancilla_latency

namespace routing_latency
sys_certify_resources from "FormalRV/Examples/MachineParameters/routing_latency.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 900 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end routing_latency

namespace decoder_latency
sys_certify_resources from "FormalRV/Examples/MachineParameters/decoder_latency.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 2750 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end decoder_latency

namespace magic_latency
sys_certify_resources from "FormalRV/Examples/MachineParameters/magic_latency.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 3 4800 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end magic_latency

namespace frame_latency
sys_certify_resources from "FormalRV/Examples/MachineParameters/frame_latency.sysprog"
theorem hand_observation : TextResourceAudit.Matches certificate 2 3175 := by
  decide +kernel

/-- All six service capacities hold on every interval, including request boundaries. -/
theorem every_interval (axis : MachineContract.Axis) (start finish : Nat) :
    (∑ t ∈ Finset.Ico start finish,
      Laws.loadAt (MachineContract.weight timing program.env axis
        (extra := VerifiedResources.factoryDemand factories))
        (MachineContract.traceWindows timing program.env ops) t) ≤
      MachineContract.capacity supply axis * (finish - start) :=
  MachineContract.check_interval_bound timing program.env supply ledger.peak ops
    certificate.execution.region.capacity axis start finish

#verify_clean hand_observation
#verify_clean every_interval
end frame_latency

end FormalRV.Examples.MachineParameters
