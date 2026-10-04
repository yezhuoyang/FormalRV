import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.ServiceSweepAdmission

/-! Recompute service admission on the existing hand-calculated machine-parameter examples.
Every operation and every supply field comes from the printed source. The numerical peak
arguments are the authored test observations; the original Proofs module separately certifies
their lifetime and protocol. This module checks service equivalence and capacity rejection,
not a replacement lifetime proof. Latency/protocol controls remain in Controls and the VM suite. -/
namespace FormalRV.Examples.MachineParameters.Sweep
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

theorem adjacent : ServiceSweep.check 3 [⟨0, 1500, 3⟩, ⟨1500, 3000, 3⟩] = true := by decide +kernel
theorem overlap : ServiceSweep.check 3 [⟨0, 1500, 3⟩, ⟨1499, 2999, 3⟩] = false := by decide +kernel
theorem duplicate : ServiceSweep.check 3 [⟨0, 1500, 3⟩, ⟨0, 1500, 3⟩] = false := by decide +kernel
theorem duplicate_fits : ServiceSweep.check 6 [⟨0, 1500, 3⟩, ⟨0, 1500, 3⟩] = true := by
  decide +kernel
theorem unordered : ServiceSweep.check 3 [⟨1500, 3000, 3⟩, ⟨0, 1500, 3⟩] = true := by decide +kernel
theorem empty_windows : ServiceSweep.check 0 [⟨7, 7, 91⟩, ⟨9, 2, 73⟩] = true := by decide +kernel
theorem degenerate_old_sweep_control :
    ServiceSweep.check 0 (ServiceSweep.windows wDecode Laws.degen3) = true := by decide +kernel
#verify_clean adjacent
#verify_clean overlap
#verify_clean duplicate
#verify_clean duplicate_fits
#verify_clean unordered
#verify_clean empty_windows
#verify_clean degenerate_old_sweep_control

namespace qubit_capacity
sys_def program from "FormalRV/Examples/MachineParameters/qubit_capacity.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/qubit_capacity.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/qubit_capacity.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/qubit_capacity.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    2 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end qubit_capacity

namespace gate_slots
sys_def program from "FormalRV/Examples/MachineParameters/gate_slots.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/gate_slots.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/gate_slots.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/gate_slots.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    2 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end gate_slots

namespace factory_slots
sys_def program from "FormalRV/Examples/MachineParameters/factory_slots.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/factory_slots.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/factory_slots.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 6 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 6 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/factory_slots.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    6 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end factory_slots

namespace decoder_slots
sys_def program from "FormalRV/Examples/MachineParameters/decoder_slots.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/decoder_slots.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/decoder_slots.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/decoder_slots.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    2 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end decoder_slots

namespace classical_fractional
sys_def program from "FormalRV/Examples/MachineParameters/classical_fractional.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/classical_fractional.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/classical_fractional.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/classical_fractional.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    3 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end classical_fractional

namespace classical_submicrosecond
sys_def program from "FormalRV/Examples/MachineParameters/classical_submicrosecond.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/classical_submicrosecond.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/classical_submicrosecond.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/classical_submicrosecond.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    2 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end classical_submicrosecond

namespace classical_overlap
sys_def program from "FormalRV/Examples/MachineParameters/classical_overlap.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/classical_overlap.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/classical_overlap.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 4 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 4 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/classical_overlap.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    4 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end classical_overlap

namespace classical_adjacent
sys_def program from "FormalRV/Examples/MachineParameters/classical_adjacent.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/classical_adjacent.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/classical_adjacent.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 6 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 6 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/classical_adjacent.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    6 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end classical_adjacent

namespace routing_fractional
sys_def program from "FormalRV/Examples/MachineParameters/routing_fractional.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/routing_fractional.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/routing_fractional.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/routing_fractional.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    3 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end routing_fractional

namespace routing_submicrosecond
sys_def program from "FormalRV/Examples/MachineParameters/routing_submicrosecond.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/routing_submicrosecond.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/routing_submicrosecond.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/routing_submicrosecond.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    2 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end routing_submicrosecond

namespace routing_overlap
sys_def program from "FormalRV/Examples/MachineParameters/routing_overlap.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/routing_overlap.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/routing_overlap.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 5 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 5 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/routing_overlap.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    5 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end routing_overlap

namespace routing_adjacent
sys_def program from "FormalRV/Examples/MachineParameters/routing_adjacent.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/routing_adjacent.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/routing_adjacent.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 6 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 6 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/routing_adjacent.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    6 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end routing_adjacent

namespace ancilla_fractional
sys_def program from "FormalRV/Examples/MachineParameters/ancilla_fractional.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/ancilla_fractional.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/ancilla_fractional.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/ancilla_fractional.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    3 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end ancilla_fractional

namespace ancilla_submicrosecond
sys_def program from "FormalRV/Examples/MachineParameters/ancilla_submicrosecond.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/ancilla_submicrosecond.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/ancilla_submicrosecond.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/ancilla_submicrosecond.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    2 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end ancilla_submicrosecond

namespace ancilla_overlap
sys_def program from "FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/ancilla_overlap.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 4 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 4 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/ancilla_overlap.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    4 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end ancilla_overlap

namespace ancilla_adjacent
sys_def program from "FormalRV/Examples/MachineParameters/ancilla_adjacent.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/ancilla_adjacent.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/ancilla_adjacent.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/ancilla_adjacent.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    3 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end ancilla_adjacent

namespace classical_decode_batch
sys_def program from "FormalRV/Examples/MachineParameters/classical_decode_batch.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/classical_decode_batch.sysprog"
sys_contract_fields fields "spec" from
  "FormalRV/Examples/MachineParameters/classical_decode_batch.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 5 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 5 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
sys_contract_fields negativeFields "machine" from
  "FormalRV/Examples/MachineParameters/controls/classical_decode_batch.sysprog"
def negativeSupply := (MachineContract.supplyOf negativeFields).toOption.get (by decide +kernel)
theorem insufficient_supply : ServiceSweepAdmission.machine timing program.env negativeSupply
    5 ops (VerifiedResources.factoryDemand factories) = false := by decide +kernel
#verify_clean insufficient_supply
end classical_decode_batch

namespace gate1_latency
sys_def program from "FormalRV/Examples/MachineParameters/gate1_latency.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/gate1_latency.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/gate1_latency.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 1 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 1 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
end gate1_latency

namespace gate2_latency
sys_def program from "FormalRV/Examples/MachineParameters/gate2_latency.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/gate2_latency.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/gate2_latency.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
end gate2_latency

namespace measure_latency
sys_def program from "FormalRV/Examples/MachineParameters/measure_latency.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/measure_latency.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/measure_latency.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 1 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 1 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
end measure_latency

namespace ancilla_latency
sys_def program from "FormalRV/Examples/MachineParameters/ancilla_latency.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/ancilla_latency.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/ancilla_latency.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 1 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 1 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
end ancilla_latency

namespace routing_latency
sys_def program from "FormalRV/Examples/MachineParameters/routing_latency.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/routing_latency.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/routing_latency.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
end routing_latency

namespace decoder_latency
sys_def program from "FormalRV/Examples/MachineParameters/decoder_latency.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/decoder_latency.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/decoder_latency.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
end decoder_latency

namespace magic_latency
sys_def program from "FormalRV/Examples/MachineParameters/magic_latency.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/magic_latency.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/magic_latency.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 3 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
end magic_latency

namespace frame_latency
sys_def program from "FormalRV/Examples/MachineParameters/frame_latency.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/MachineParameters/frame_latency.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/MachineParameters/frame_latency.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory fields)
sys_trace ops := Materialize.materialize 4096 program.witness program.gadgets program.body
theorem source_exact :
    Materialize.materialize 4096 program.witness program.gadgets program.body = some ops := by
  decide +kernel
theorem swept : ServiceSweepAdmission.machine timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by decide +kernel
theorem canonical : MachineContract.check timing program.env supply 2 ops
    (VerifiedResources.factoryDemand factories) = true := by
  rw [← ServiceSweepAdmission.machine_eq]
  exact swept
#verify_clean source_exact
#verify_clean swept
#verify_clean canonical
end frame_latency

end FormalRV.Examples.MachineParameters.Sweep

