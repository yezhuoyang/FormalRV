import FormalRV.Examples.FTQVM.GadgetSpec

/-!
Whole-program contracts for both printed machines. Calls are expanded by Materialize and checked
with the same lifetime/protocol/service rules as gadget bodies. This is a resource example;
factory state preparation and fault-tolerant quantum correctness are separate obligations.
-/

namespace FormalRV.Examples.FTQVM.ProgramSpec

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open AuthoredResourceSpec VerifiedResources MachineSpec

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def budget : Budget := (readBudget specs).get (by decide +kernel)

def spaceCertificate :=
  (StructuredResources.certifyFile 64 timing spaceSupply factories space).get (by decide +kernel)

def fastCertificate :=
  (StructuredResources.certifyFile 64 timing fastSupply factories fast).get (by decide +kernel)

theorem declared_budget : budget = ⟨137, 123175000⟩ := by decide +kernel

theorem budgets_accepted : budget.check spaceCertificate.region = true ∧
    budget.check fastCertificate.region = true := by decide +kernel

theorem space_bounds : spaceCertificate.region.ledger.peak ≤ budget.qubits ∧
    ∀ w ∈ MachineContract.traceWindows timing space.env spaceCertificate.region.ops,
      w.2.1 ≤ budget.runtimeNs := budget.sound spaceCertificate.region budgets_accepted.1

theorem fast_bounds : fastCertificate.region.ledger.peak ≤ budget.qubits ∧
    ∀ w ∈ MachineContract.traceWindows timing fast.env fastCertificate.region.ops,
      w.2.1 ≤ budget.runtimeNs := budget.sound fastCertificate.region budgets_accepted.2

theorem actual_trace_peak_and_return : spaceCertificate.ops.length = 12 ∧
    spaceCertificate.ops = fastCertificate.ops ∧ spaceCertificate.region.ledger.peak = 137 ∧
    spaceCertificate.region.ledger.live.map Lifetimes.Lease.key = dataInputs 2 := by decide +kernel

/-- The runtime budget includes completion, including decoding, rather than only last start. -/
theorem completion_attained :
    (MachineContract.traceWindows timing space.env spaceCertificate.ops).any
      (fun w ↦ w.2.1 == budget.runtimeNs) = true := by decide +kernel

theorem space_service_bound (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing space.env axis (extra := factoryDemand factories))
      (MachineContract.traceWindows timing space.env spaceCertificate.ops) time ≤
        MachineContract.capacity spaceSupply axis :=
  StructuredResources.services_fit spaceCertificate axis time

theorem fast_service_bound (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing fast.env axis (extra := factoryDemand factories))
      (MachineContract.traceWindows timing fast.env fastCertificate.ops) time ≤
        MachineContract.capacity fastSupply axis :=
  StructuredResources.services_fit fastCertificate axis time

/-- One reusable rule covers every program prefix, including inside either gadget call. -/
theorem space_prefix_bound (before after : List SysOp)
    (split : spaceCertificate.ops = before ++ after) (mid : Lifetimes.Ledger)
    (run : Lifetimes.run timing space.env before
      (Lifetimes.initial (dataInputs (spaceCertificate.totals.data.eval space.env))) = some mid) :
    mid.live.length ≤ spaceSupply.qubits :=
  StructuredResources.prefix_qubits_fit spaceCertificate before after split mid run

theorem smaller_pool_refused :
    (StructuredResources.certifyFile 64 timing { spaceSupply with qubits := 136 }
      factories space).isNone = true := by decide +kernel

theorem missing_decode_refused :
    (certify timing space.env spaceSupply factories 2
      (Materialize.asProgram (spaceCertificate.ops.filter fun op ↦
        match op.kind with | .decodeSyndrome _ => false | _ => true))).isNone = true := by
  decide +kernel

theorem missing_releases_refused :
    (certify timing space.env spaceSupply factories 2
      (Materialize.asProgram (spaceCertificate.ops.filter fun op ↦
        match op.kind with | .releaseAncilla _ => false | _ => true))).isNone = true := by
  decide +kernel

theorem missing_factory_workspace_release_refused :
    (certify timing space.env spaceSupply factories 2
      (Materialize.asProgram (spaceCertificate.ops.filter fun op ↦
        match op.kind with
        | .releaseAncilla count => count.eval space.env != 128
        | _ => true))).isNone = true := by decide +kernel

theorem missing_magic_output_release_refused :
    (certify timing space.env spaceSupply factories 2
      (Materialize.asProgram (spaceCertificate.ops.filter fun op ↦
        match op.kind with
        | .releaseAncilla count => count.eval space.env != 7
        | _ => true))).isNone = true := by decide +kernel

/-- The workspace is physical storage; the factory slot is a timed service reservation. -/
theorem factory_slot_returned :
    Laws.loadAt (MachineContract.weight timing space.env .factories
      (extra := factoryDemand factories))
      (MachineContract.traceWindows timing space.env spaceCertificate.ops)
      budget.runtimeNs = 0 := by
  decide +kernel

theorem mismatched_machine_timing_refused :
    machineBinds spaceFields space { timing with magicLatencyNs := 1 } spaceSupply = false := by
  decide +kernel

#verify_clean spaceCertificate
#verify_clean fastCertificate
#verify_clean declared_budget
#verify_clean budgets_accepted
#verify_clean space_bounds
#verify_clean fast_bounds
#verify_clean actual_trace_peak_and_return
#verify_clean completion_attained
#verify_clean space_service_bound
#verify_clean fast_service_bound
#verify_clean space_prefix_bound
#verify_clean smaller_pool_refused
#verify_clean missing_decode_refused
#verify_clean missing_releases_refused
#verify_clean missing_factory_workspace_release_refused
#verify_clean missing_magic_output_release_refused
#verify_clean factory_slot_returned
#verify_clean mismatched_machine_timing_refused

end FormalRV.Examples.FTQVM.ProgramSpec
