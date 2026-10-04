import FormalRV.QParamSpecSys.StructuredResources

/-! The complete actual R2 Steane surgery trace, checked by the existing resource interpreters. -/

namespace FormalRV.Examples.CompilerExport.SurgeryResourceCertificate

-- ReviewQecExamples regenerates this native fixture; SurgeryPreparationAudit checks its freshness.

open FormalRV.System.SysProg FormalRV.QParamSpecSys

#sys_roundtrip "compiler/examples/checked_surgery.sysprog"
sys_def emitted from "compiler/examples/checked_surgery.sysprog"

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def timing : SysParams := ⟨5, 7, 11, 3, 13, 17, 19, 23⟩
def supply : MachineContract.Supply := ⟨15, 0, 1, 1, 1059, 385, 2000⟩

def ops : List SysOp :=
  (Materialize.materialize 512 emitted.witness emitted.gadgets emitted.body).getD []

def finalLedger : Lifetimes.Ledger :=
  (Lifetimes.run timing emitted.env ops (Lifetimes.initial (VerifiedResources.dataInputs 7))).getD
    (Lifetimes.initial (VerifiedResources.dataInputs 7))

def region : VerifiedResources.Certificate timing emitted.env supply [] 7
    (Materialize.asProgram ops) where
  ops := ops
  exactTrace := Materialize.flatten_asProgram ops
  supportedTrace := by decide +kernel
  factoryContracts := by decide +kernel
  ledger := finalLedger
  lifetime := by decide +kernel
  protocol := by decide +kernel
  returned := by decide +kernel
  capacity := by decide +kernel

def certificate : StructuredResources.FileCertificate timing supply [] emitted where
  totals := ⟨.lit 7, .lit 25, .lit 19, .lit 19⟩
  declared := by decide +kernel
  parameterPoint := by decide +kernel
  widthsClosed := by decide +kernel
  timingDeclared := by decide +kernel
  fuel := 512
  ops := ops
  materialized := by decide +kernel
  region := region
  bounds := by decide +kernel

theorem physical_peak : finalLedger.peak = 15 := by decide +kernel
theorem all_temporary_qubits_returned : finalLedger.live.length = 7 := by decide +kernel
theorem all_instructions_counted : ops.length = 197 := by decide +kernel
theorem inferred_supply :
    MachineContract.requiredSupply timing emitted.env finalLedger.peak ops
      (VerifiedResources.factoryDemand []) = supply := by decide +kernel

#verify_clean region
#verify_clean certificate
#verify_clean physical_peak
#verify_clean all_temporary_qubits_returned
#verify_clean all_instructions_counted
#verify_clean inferred_supply

end FormalRV.Examples.CompilerExport.SurgeryResourceCertificate
