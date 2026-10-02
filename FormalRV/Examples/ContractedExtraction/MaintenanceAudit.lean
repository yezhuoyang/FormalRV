import FormalRV.Examples.ContractedExtraction.Audit
import FormalRV.Examples.ContractedExtraction.MaintenanceSource
import FormalRV.QParamSpecSys.ContractedMaintenance

/-! Actual Rules1/Rules2 output, including surgery and two contract-backed idle blocks.
The supplied profile is illustrative; concrete surgery/parent checks are not asserted FT.
-/
namespace FormalRV.Examples.ContractedExtraction.MaintenanceAudit
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamSpecSys.ContractedMaintenance
set_option maxRecDepth 200000
set_option maxHeartbeats 32000000

artifact_text_def qecText from "FormalRV/Examples/ContractedExtraction/Maintenance.qec"
artifact_text_def ppmText from "FormalRV/Examples/ContractedExtraction/Maintenance.qppm"
sys_def emitted from "FormalRV/Examples/ContractedExtraction/Maintenance.sysprog"
#sys_roundtrip "FormalRV/Examples/ContractedExtraction/Maintenance.sysprog"

theorem input_read : ArtifactRead.source ppmText = some MaintenanceSource.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars ppmText
  simp only [String.toList_ofList]
  rfl

theorem source_text : ArtifactSurface.significantLines qecText =
    ArtifactSurface.targetLines MaintenanceSource.target :=
  ArtifactSurface.checkTarget_sound qecText MaintenanceSource.target (by
    unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

theorem declared_code : MaintenanceSource.target.codes = [profile.code] := by decide +kernel

def ops : List SysOp :=
  (Materialize.materialize 512 emitted.witness emitted.gadgets emitted.body).getD []
def ledger : Lifetimes.Ledger :=
  (Lifetimes.run timing emitted.env ops
    (Lifetimes.initial (VerifiedResources.dataInputs 21))).getD
      (Lifetimes.initial (VerifiedResources.dataInputs 21))
def supply : MachineContract.Supply := ⟨52, 1, 3, 3, 525, 385, 1200⟩

def admitted := certify 512 profile timing supply [] emitted
theorem accepted : admitted.isSome = true := by decide +kernel
def certificate : Certificate profile timing supply [] emitted :=
  admitted.get (by simpa using accepted)

def isExtraction (op : SysOp) : Bool := match op.kind with
  | .idleExtract _ _ => true
  | _ => false
def extractions : List SysOp := ops.filter isExtraction

theorem all_idle_blocks_maintained :
    (extractions.map (fun op ↦ Lifetimes.keysOf emitted.env 1 (op.qubits.take 1))) =
      [ (List.range 7).map (fun i ↦ (Reg.data, 7 + i)),
        (List.range 7).map (fun i ↦ (Reg.data, 14 + i)) ] := by decide +kernel

theorem distinct_complete_workspace :
    extractions.map (fun op ↦ Lifetimes.keysOf emitted.env 1 (op.qubits.drop 1)) =
      [ (List.range 24).map (fun i ↦ (Reg.anc, 49 + i)),
        (List.range 24).map (fun i ↦ (Reg.anc, 73 + i)) ] := by decide +kernel

theorem distinct_complete_records :
    extractions.map (fun op ↦ Protocol.recordKeys emitted.env op.writes) =
      [ (List.range 21).map (fun i ↦ (CReg.syndrome, 39 + i)),
        (List.range 21).map (fun i ↦ (CReg.syndrome, 60 + i)) ] := by decide +kernel

theorem physical_peak : ledger.peak = 52 := by decide +kernel
theorem all_temporary_qubits_returned : ledger.live.length = 21 := by decide +kernel
theorem exact_service_supply : MachineContract.requiredSupply timing emitted.env ledger.peak ops
    (extra profile []) = supply := by decide +kernel

theorem smaller_workspace_contract_rejected :
    (certify 512 { profile with ancillasPerRound := 7 } timing supply [] emitted).isNone =
      true := by
  decide +kernel

theorem missing_flags_contract_rejected :
    (certify 512 { profile with recordsPerRound := 6 } timing supply [] emitted).isNone = true := by
  decide +kernel

-- Exercise the whole-file ledger and protocol on mutations of the actual expanded trace.
def replayFile (changed : List SysOp) := { emitted with
  gadgets := [], body := Materialize.asProgram changed }

theorem removed_workspace_rejected :
    (certify 512 profile timing supply [] (replayFile (ops.map (fun op ↦
      if isExtraction op then { op with qubits := op.qubits.take 1 } else op)))).isNone =
        true := by decide +kernel

theorem removed_maintenance_rejected :
    (certify 512 profile timing supply [] (replayFile (ops.filter
      (fun op ↦ !isExtraction op)))).isNone = true := by decide +kernel

theorem insufficient_peak_rejected :
    (certify 512 profile timing { supply with qubits := 51 } [] emitted).isNone = true := by
  decide +kernel

theorem insufficient_internal_service_rejected :
    (certify 512 profile timing { supply with gates := 2 } [] emitted).isNone = true := by
  decide +kernel

#verify_clean source_text
#verify_clean input_read
#verify_clean declared_code
#verify_clean certificate
#verify_clean all_idle_blocks_maintained
#verify_clean distinct_complete_workspace
#verify_clean distinct_complete_records
#verify_clean physical_peak
#verify_clean all_temporary_qubits_returned
#verify_clean exact_service_supply
#verify_clean smaller_workspace_contract_rejected
#verify_clean missing_flags_contract_rejected
#verify_clean removed_workspace_rejected
#verify_clean removed_maintenance_rejected
#verify_clean insufficient_peak_rejected
#verify_clean insufficient_internal_service_rejected
end FormalRV.Examples.ContractedExtraction.MaintenanceAudit
