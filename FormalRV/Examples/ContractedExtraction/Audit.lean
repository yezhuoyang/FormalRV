import FormalRV.Examples.ContractedExtraction.DirectSource
import FormalRV.Compile.ArtifactRead
import FormalRV.Compile.ArtifactText

/-! Actual native output under illustrative service assumptions, not an implemented FT protocol. -/
namespace FormalRV.Examples.ContractedExtraction
open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Compile.ContractedExtraction
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def qecText from "FormalRV/Examples/ContractedExtraction/Direct.qec"
sys_def emitted from "FormalRV/Examples/ContractedExtraction/Direct.sysprog"
#sys_roundtrip "FormalRV/Examples/ContractedExtraction/Direct.sysprog"

-- The QEC header has no separate syndrome-total field. Bind all printed source fields;
-- the certificate checks the explicit extraction and decoder bands themselves.
theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

def timing : SysParams := ⟨5, 7, 80, 20, 13, 40, 19, 5⟩
-- Authored capacities, deliberately separate from inferred demand.
def supply : MachineContract.Supply := ⟨23, 1, 3, 3, 350, 5, 800⟩
def admitted := certify source profile timing emitted.env supply emitted.body
theorem accepted : admitted.isSome = true := by decide +kernel
def region := admitted.get (by simpa using accepted)

def certificate : FileCertificate source profile timing supply emitted where
  parameters := by decide +kernel
  totals := ⟨.lit 7, .mul (.var "r") (.lit 8), .lit 0, .mul (.var "r") (.lit 7)⟩
  declared := by decide +kernel
  dataWidth := by decide +kernel
  timingDeclared := by decide +kernel
  parameterPoint := by decide +kernel
  region := region
  bounds := by decide +kernel

theorem peak_includes_extra_workspace : region.ledger.peak = 23 := by decide +kernel
theorem all_workspace_returned : region.ledger.live.length = 7 := by decide +kernel
theorem exact_services : MachineContract.requiredSupply timing emitted.env region.ledger.peak
    region.ops (demand profile) = supply := by decide +kernel

-- An opaque instruction is still refused by the ordinary strict primitive checker.
theorem no_uncontracted_certificate :
    (VerifiedResources.certify timing emitted.env supply [] 7 emitted.body).isNone = true := by
  decide +kernel

def acceptedWith (c : Contract) (m : SysParams) (s : MachineContract.Supply)
    (ops : List SysOp) : Bool :=
  (certify source c m emitted.env s (Materialize.asProgram ops)).isSome

theorem missing_instructions_rejected :
    (List.range 4).all (fun i ↦ !acceptedWith profile timing supply (region.ops.eraseIdx i)) =
      true := by decide +kernel

theorem duplicated_extraction_rejected :
    acceptedWith profile timing supply
      (region.ops.take 2 ++ region.ops.drop 1) = false := by decide +kernel

theorem reduced_emitted_allocation_rejected :
    acceptedWith profile timing supply
      (region.ops.modify 0 (fun op ↦ { op with kind := .requestAncilla (.lit 15) })) =
        false := by decide +kernel

theorem removed_extraction_workspace_rejected :
    acceptedWith profile timing supply
      (region.ops.modify 1 (fun op ↦ { op with qubits := op.qubits.take 1 })) =
        false := by decide +kernel

theorem omitted_emitted_records_rejected :
    acceptedWith profile timing supply
      (region.ops.modify 1 (fun op ↦ { op with writes := [] })) = false := by decide +kernel

theorem missing_extra_workspace_rejected :
    acceptedWith { profile with ancillasPerRound := 9 } timing supply region.ops = false := by
  decide +kernel

theorem missing_flag_records_rejected :
    acceptedWith { profile with recordsPerRound := 8 } timing supply region.ops = false := by
  decide +kernel

theorem insufficient_time_rejected :
    acceptedWith { profile with minimumRoundNs := 129 } timing supply region.ops = false := by
  decide +kernel

theorem insufficient_supplies_rejected :
    [ { supply with qubits := 22 }, { supply with gates := 2 },
      { supply with factories := 0 }, { supply with decoders := 2 },
      { supply with classicalBitsPerUs := 349 }, { supply with routedQubitsPerUs := 4 },
      { supply with ancillaQubitsPerUs := 799 } ].all
      (fun s ↦ !acceptedWith profile timing s region.ops) = true := by decide +kernel

theorem changed_signed_code_rejected :
    acceptedWith { profile with code := { profile.code with stabs := [] } }
      timing supply region.ops = false := by decide +kernel

#verify_clean source_text
#verify_clean certificate
#verify_clean peak_includes_extra_workspace
#verify_clean all_workspace_returned
#verify_clean exact_services
#verify_clean no_uncontracted_certificate
#verify_clean missing_instructions_rejected
#verify_clean duplicated_extraction_rejected
#verify_clean reduced_emitted_allocation_rejected
#verify_clean removed_extraction_workspace_rejected
#verify_clean omitted_emitted_records_rejected
#verify_clean missing_extra_workspace_rejected
#verify_clean missing_flag_records_rejected
#verify_clean insufficient_time_rejected
#verify_clean insufficient_supplies_rejected
#verify_clean changed_signed_code_rejected
end FormalRV.Examples.ContractedExtraction
