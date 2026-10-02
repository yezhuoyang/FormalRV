import FormalRV.Examples.ContractedExtraction.Audit
import FormalRV.Examples.ContractedExtraction.AddressedSource
import FormalRV.QParamSpecSys.ContractedMaintenance

/-! Actual addressed and idle extraction under an illustrative implementation contract.
This accounts for workspace, flag records and coupled decoding; it does not assert surgery FT.
-/
namespace FormalRV.Examples.ContractedExtraction.AddressedAudit
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamSpecSys.ContractedMaintenance
set_option maxRecDepth 200000
set_option maxHeartbeats 32000000

artifact_text_def qecText from "FormalRV/Examples/ContractedExtraction/Addressed.qec"
artifact_text_def ppmText from "FormalRV/Examples/ContractedExtraction/Addressed.qppm"
sys_def emitted from "FormalRV/Examples/ContractedExtraction/Addressed.sysprog"
#sys_roundtrip "FormalRV/Examples/ContractedExtraction/Addressed.sysprog"

theorem input_read : ArtifactRead.source ppmText = some AddressedSource.source := by
  unfold ArtifactRead.source ArtifactRead.lines ArtifactSurface.significantChars ppmText
  simp only [String.toList_ofList]
  rfl

theorem source_text : ArtifactSurface.significantLines qecText =
    ArtifactSurface.targetLines AddressedSource.target :=
  ArtifactSurface.checkTarget_sound qecText AddressedSource.target (by
    unfold ArtifactSurface.checkTarget ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

theorem declared_code : AddressedSource.target.codes = [profile.code] := by decide +kernel

def ops : List SysOp :=
  (Materialize.materialize 512 emitted.witness emitted.gadgets emitted.body).getD []

def ledger : Lifetimes.Ledger :=
  (Lifetimes.run timing emitted.env ops
    (Lifetimes.initial (VerifiedResources.dataInputs 21))).getD
      (Lifetimes.initial (VerifiedResources.dataInputs 21))

def supply : MachineContract.Supply := ⟨76, 1, 3, 3, 525, 385, 1200⟩
def admitted := certify 512 profile timing supply [] emitted
theorem accepted : admitted.isSome = true := by decide +kernel
def certificate : Certificate profile timing supply [] emitted :=
  admitted.get (by simpa using accepted)

def isExtraction (op : SysOp) : Bool := match op.kind with
  | .idleExtract _ _ => true
  | _ => false
def extractions : List SysOp := ops.filter isExtraction

theorem every_data_block_covered :
    extractions.map (fun op ↦ Lifetimes.keysOf emitted.env 1 (op.qubits.take 1)) =
      (List.range 3).map (fun b ↦ (List.range 7).map (fun i ↦ (Reg.data, b * 7 + i))) := by
  decide +kernel

theorem complete_workspace :
    extractions.map (fun op ↦ Lifetimes.keysOf emitted.env 1 (op.qubits.drop 1)) =
      [7, 55, 79].map (fun base ↦ (List.range 24).map (fun i ↦ (Reg.anc, base + i))) := by
  decide +kernel

theorem ordinary_and_flag_records :
    extractions.map (fun op ↦ op.writes.map (fun band ↦ (band.base.eval emitted.env,
      band.lenOf emitted.env))) = [[(0, 18), (18, 3)], [(42, 21)], [(63, 21)]] := by
  decide +kernel

theorem physical_peak : ledger.peak = 76 := by decide +kernel
theorem all_temporary_qubits_returned : ledger.live.length = 21 := by decide +kernel
theorem exact_service_supply : MachineContract.requiredSupply timing emitted.env ledger.peak ops
    (extra profile []) = supply := by decide +kernel

def replayFile (changed : List SysOp) := { emitted with
  gadgets := [], body := Materialize.asProgram changed }

theorem omitted_flag_writes_rejected :
    (certify 512 profile timing supply [] (replayFile (ops.map (fun op ↦
      if op.writes.length = 2 then { op with writes := op.writes.take 1 } else op)))).isNone =
        true := by decide +kernel

theorem omitted_flag_reads_rejected :
    (certify 512 profile timing supply [] (replayFile (ops.map (fun op ↦
      if op.reads.length = 2 then { op with reads := op.reads.take 1 } else op)))).isNone =
        true := by decide +kernel

theorem omitted_extraction_rejected :
    (certify 512 profile timing supply [] (replayFile
      (ops.filter (fun op ↦ !isExtraction op)))).isNone = true := by decide +kernel

theorem insufficient_workspace_contract_rejected :
    (certify 512 { profile with ancillasPerRound := 7 } timing supply [] emitted).isNone =
      true := by decide +kernel

sys_def limited from "FormalRV/Examples/ContractedExtraction/AddressedLimited.sysprog"
#sys_roundtrip "FormalRV/Examples/ContractedExtraction/AddressedLimited.sysprog"
def limitedSupply : MachineContract.Supply := { supply with classicalBitsPerUs := 500 }
def limitedAdmission := certify 512 profile timing limitedSupply [] limited
theorem limited_accepted : limitedAdmission.isSome = true := by decide +kernel
def limitedCertificate : Certificate profile timing limitedSupply [] limited :=
  limitedAdmission.get (by simpa using limited_accepted)
def limitedOps : List SysOp :=
  (Materialize.materialize 512 limited.witness limited.gadgets limited.body).getD []

theorem all_three_decoders_pay_flag_transfer :
    (limitedOps.filterMap (fun op ↦ match op.kind with
      | .decodeSyndromeInput _ input => some (input.eval limited.env)
      | _ => none)) = [42, 42, 42] := by decide +kernel

-- Reproduce the old maintenance path: 21 records in 40 ns exceeds 500 bits/us.
def oldMaintenanceFile : FormalRV.QParamSys.Parser.SysFile := { limited with
  gadgets := []
  body := Materialize.asProgram (limitedOps.map (fun (op : SysOp) ↦ match op.kind with
    | .decodeSyndromeInput r _ =>
      if op.reads.length = 1 then { op with kind := .decodeSyndrome r } else op
    | _ => op)) }

theorem old_maintenance_latency_rejected :
    (certify 512 profile timing limitedSupply [] oldMaintenanceFile).isNone = true := by
  decide +kernel

#verify_clean input_read
#verify_clean source_text
#verify_clean declared_code
#verify_clean certificate
#verify_clean every_data_block_covered
#verify_clean complete_workspace
#verify_clean ordinary_and_flag_records
#verify_clean physical_peak
#verify_clean all_temporary_qubits_returned
#verify_clean exact_service_supply
#verify_clean omitted_flag_writes_rejected
#verify_clean omitted_flag_reads_rejected
#verify_clean omitted_extraction_rejected
#verify_clean insufficient_workspace_contract_rejected
#verify_clean limitedCertificate
#verify_clean all_three_decoders_pay_flag_transfer
#verify_clean old_maintenance_latency_rejected

end FormalRV.Examples.ContractedExtraction.AddressedAudit
