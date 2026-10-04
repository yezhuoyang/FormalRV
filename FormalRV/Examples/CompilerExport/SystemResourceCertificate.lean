import FormalRV.QParamSpecSys.Certificate.VerifiedResources

/-!
Resource certificate for a file emitted by the actual OCaml R2 instruction builders.
Regenerate with `resource_lifetimes.exe --write-fixture examples/checked_system.sysprog`.
The fixture contains all eight checks of one surface-d3 extraction round, a decode, and a
factory request whose output is discarded. No quantum-semantic claim is made by this file.
-/

namespace FormalRV.Examples.CompilerExport.SystemResourceCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamSpecSys.VerifiedResources

#sys_roundtrip "compiler/examples/checked_system.sysprog"
sys_def emitted from "compiler/examples/checked_system.sysprog"

/-- Small artificial latencies from the fixture's authored header, in nanoseconds. -/
def timing : SysParams := ⟨5, 7, 11, 3, 13, 17, 19, 23⟩
def env : String → Nat := fun _ => 0
def supply : MachineContract.Supply := ⟨36, 1, 1, 1, 471, 385, 3000⟩

/-- Artificial test contract: nine output qubits, eighteen workspace qubits, and explicit
internal reservations held for the nineteen-nanosecond request. These are engineering test
assumptions, not measured costs of a physical distillation circuit. -/
def factories : List FactoryFootprint := [{
  state := 0
  outputQubits := 9
  workspaceQubits := 18
  minimumLatencyNs := 19
  services := ⟨1, 1, 2, 3⟩ }]

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def ops : List SysOp := (Lifetimes.flatten emitted.body).getD []
def finalLedger : Lifetimes.Ledger :=
  (Lifetimes.run timing env ops (Lifetimes.initial (dataInputs 9))).getD
    (Lifetimes.initial (dataInputs 9))

/-- Every condition checks the parsed production artifact rather than a copied instruction list. -/
def certificate : Certificate timing env supply factories 9 emitted.body where
  ops := ops
  exactTrace := by decide +kernel
  supportedTrace := by decide +kernel
  factoryContracts := by decide +kernel
  ledger := finalLedger
  lifetime := by decide +kernel
  protocol := by decide +kernel
  returned := by decide +kernel
  capacity := by decide +kernel

/-- Input data and every ancilla/record access agree with the actual file's declared widths. -/
def fileCertificate : FileCertificate timing env supply factories emitted where
  totals := ⟨.lit 9, .lit 35, .lit 0, .lit 8⟩
  declared := by decide +kernel
  timingDeclared := by decide +kernel
  parameterPoint := by decide +kernel
  region := certificate
  bounds := by decide +kernel

/-- Includes the nine ambient data qubits, the delivered state, and all factory workspace. -/
theorem physical_peak : certificate.ledger.peak = 36 := by decide +kernel

/-- All temporary quantum storage is returned; the nine input data qubits remain owned. -/
theorem all_temporary_storage_returned : certificate.ledger.live.length = 9 := by decide +kernel

/-- Recover the minimum per-axis provisions needed by the fixture's exact fixed schedule. -/
theorem inferred_supply :
    MachineContract.requiredSupply timing env certificate.ledger.peak certificate.ops
      (factoryDemand factories) = supply := by
  decide +kernel

/-- A one-qubit-smaller physical pool is rejected on exactly the same emitted operations. -/
theorem smaller_pool_rejected :
    MachineContract.check timing env { supply with qubits := 35 }
      certificate.ledger.peak certificate.ops (factoryDemand factories) = false := by decide +kernel

/-- A smaller claimed factory workspace cannot satisfy the separately authored contract. -/
theorem underdeclared_factory_refused :
    factoryFits timing env factories
      { kind := .requestMagic 0, qubits := [⟨.anc, .lit 8, some (.lit 16), none⟩]
        work := [⟨.anc, .lit 17, some (.lit 33), none⟩]
        startAt := ⟨.lit 424, .ns⟩ } = false := by decide

/-- One generic rule now proves each service bound at every time for this actual artifact. -/
theorem service_bound (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing env axis (extra := factoryDemand factories))
      (MachineContract.traceWindows timing env certificate.ops) time ≤
        MachineContract.capacity supply axis := services_fit certificate axis time

/-- The otherwise opaque request now has nonzero internal load on each authored service axis. -/
theorem factory_internal_services_charged :
    ([MachineContract.Axis.gates, .decoders, .classical, .routing].map fun axis =>
      Laws.loadAt (MachineContract.weight timing env axis (extra := factoryDemand factories))
        (MachineContract.traceWindows timing env certificate.ops) 424) = [1, 1, 2, 3] := by
  decide +kernel

/-- A factory requiring a second decoder no longer fits this one-decoder machine. -/
theorem hidden_decoder_demand_refused :
    (certify timing env supply (factories.map fun factory =>
      { factory with services := { factory.services with decoders := 2 } })
      9 emitted.body).isNone = true := by decide +kernel

/-- A machine declaration cannot schedule this contract faster than its required latency. -/
theorem insufficient_factory_latency_refused :
    (certify timing env supply (factories.map fun factory =>
      { factory with minimumLatencyNs := 20 }) 9 emitted.body).isNone = true := by
  decide +kernel

#verify_clean certificate
#verify_clean fileCertificate
#verify_clean physical_peak
#verify_clean all_temporary_storage_returned
#verify_clean inferred_supply
#verify_clean smaller_pool_rejected
#verify_clean underdeclared_factory_refused
#verify_clean service_bound
#verify_clean factory_internal_services_charged
#verify_clean hidden_decoder_demand_refused
#verify_clean insufficient_factory_latency_refused

end FormalRV.Examples.CompilerExport.SystemResourceCertificate
