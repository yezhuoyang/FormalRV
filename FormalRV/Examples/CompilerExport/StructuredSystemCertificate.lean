import FormalRV.QParamSpecSys.Certificate.StructuredResources

/-!
Resource certificate for full R2 output retaining a nonzero-based outer loop, an extraction loop,
and four calls to an extraction gadget. All 243 executed instructions are checked. The input text
keeps only one call site; no hand-written flat copy or representative iteration is used.
-/

namespace FormalRV.Examples.CompilerExport.StructuredSystemCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys

#sys_roundtrip "compiler/examples/checked_structured.sysprog"
sys_def emitted from "compiler/examples/checked_structured.sysprog"

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def timing : SysParams := ⟨5, 7, 11, 3, 13, 17, 19, 23⟩
def supply : MachineContract.Supply := ⟨10, 0, 1, 1, 942, 385, 334⟩

def ops : List SysOp :=
  (Materialize.materialize 256 emitted.witness emitted.gadgets emitted.body).getD []

def finalLedger : Lifetimes.Ledger :=
  (Lifetimes.run timing emitted.env ops (Lifetimes.initial (VerifiedResources.dataInputs 9))).getD
    (Lifetimes.initial (VerifiedResources.dataInputs 9))

def region : VerifiedResources.Certificate timing emitted.env supply [] 9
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
  totals := ⟨.lit 9, .lit 32, .lit 32, .lit 32⟩
  declared := by decide +kernel
  parameterPoint := by decide +kernel
  widthsClosed := by decide +kernel
  timingDeclared := by decide +kernel
  fuel := 256
  ops := ops
  materialized := by decide +kernel
  region := region
  bounds := by decide +kernel

theorem whole_source_covered :
    Materialize.Expands emitted.gadgets emitted.witness [] [] 0 emitted.body ops :=
  StructuredResources.source_expanded certificate

theorem all_iterations_counted : ops.length = 243 := by decide +kernel

theorem physical_peak : finalLedger.peak = 10 := by decide +kernel

theorem temporary_storage_returned : finalLedger.live.length = 9 := by decide +kernel

/-- The latest actual service completion is 1,673 ns, independently of declared call spans. -/
theorem completion_time :
    let windows := MachineContract.traceWindows timing emitted.env ops
    windows.all (fun window => window.2.1 ≤ 1673) = true ∧
      windows.any (fun window => window.2.1 == 1673) = true := by decide +kernel

theorem inferred_supply :
    MachineContract.requiredSupply timing emitted.env finalLedger.peak ops
      (VerifiedResources.factoryDemand []) = supply := by
  decide +kernel

private def noDecode : List SysOp := ops.filter fun op =>
  match op.kind with | .decodeSyndrome _ => false | _ => true

theorem missing_decodes_refused :
    (Protocol.check timing emitted.env [] (Materialize.asProgram noDecode)).isNone = true := by
  decide +kernel

private def noReturns : List SysOp := ops.filter fun op =>
  match op.kind with | .releaseAncilla _ => false | _ => true

/-- Distinct virtual names accumulate if no call returns its temporary storage. -/
theorem omitted_returns_raise_peak :
    ((Lifetimes.run timing emitted.env noReturns
      (Lifetimes.initial (VerifiedResources.dataInputs 9))).map Lifetimes.Ledger.peak) =
        some 41 := by decide +kernel

theorem omitted_returns_exceed_pool :
    (VerifiedResources.certify timing emitted.env supply [] 9
      (Materialize.asProgram noReturns)).isNone = true := by decide +kernel

/-- Erasing the printed syndrome base recreates the old implicit-frame artifact ambiguity. -/
private def lostRecordBase : List SysGadget := emitted.gadgets.map fun gadget =>
  if gadget.name == "surfaceRound" then
    { gadget with body := substProg [("cbase", .lit 0)] (.lit 0) gadget.body }
  else gadget

private def repeatedRecords : List SysOp :=
  (Materialize.materialize 256 emitted.witness lostRecordBase emitted.body).getD []

theorem implicit_record_frame_refused :
    (Protocol.check timing emitted.env []
      (Materialize.asProgram repeatedRecords)).isNone = true := by
  decide +kernel

#verify_clean region
#verify_clean certificate
#verify_clean whole_source_covered
#verify_clean all_iterations_counted
#verify_clean physical_peak
#verify_clean temporary_storage_returned
#verify_clean completion_time
#verify_clean inferred_supply
#verify_clean missing_decodes_refused
#verify_clean omitted_returns_raise_peak
#verify_clean omitted_returns_exceed_pool
#verify_clean implicit_record_frame_refused

end FormalRV.Examples.CompilerExport.StructuredSystemCertificate
