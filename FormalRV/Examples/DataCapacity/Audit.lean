import FormalRV.Examples.GlobalCapacity.Renamed

namespace FormalRV.Examples.DataCapacity
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

artifact_text_def shortHeader from "FormalRV/Examples/DataCapacity/Before/ShortHeader.qec"

theorem historical_parsed_and_rejected :
    (ArtifactRead.target shortHeader).map QecDataCapacity.admit = some none := by
  unfold ArtifactRead.target ArtifactRead.lines ArtifactSurface.significantChars shortHeader
  simp only [String.toList_ofList]
  decide +kernel

abbrev target := GlobalCapacity.Renamed.target

theorem missing_header_recovers :
    QecDataCapacity.admit {target with progQ := none} =
      some ⟨"LogicData", some (.var "n")⟩ := by decide +kernel

theorem zero_header_conflicts :
    QecDataCapacity.admit {target with progQ := some (.lit 0)} = none := by decide +kernel

theorem wider_header_conflicts :
    QecDataCapacity.admit {target with progQ := some (.add (.var "n") (.lit 1))} = none := by
  decide +kernel

theorem empty_is_known :
    QecDataCapacity.checkFile {target with
      progQ := some (.lit 0)
      progFormals := [.fam "Steane" (.lit 0) "LogicData"]} = true := by decide +kernel

theorem untyped_unknown_is_not_certified :
    QecDataCapacity.checkFile {target with progQ := none, progFormals := []} = false := by
  decide +kernel

theorem physical_data_exact (n : Nat) :
    (QecDataCapacity.physical ⟨"LogicData", some (.var "n")⟩ 7).map
      (fun e ↦ e.eval (fun (_ : String) ↦ n) []) = some (n * 7) := by rfl

theorem emitted_file_checked : NativePlanArtifact.DataCertificate
    GlobalCapacity.Renamed.actualSource GlobalCapacity.Renamed.actualTarget
    GlobalCapacity.Renamed.source target GlobalCapacity.Renamed.plans :=
  ⟨GlobalCapacity.Renamed.capacity_files_checked, by decide +kernel⟩

#verify_clean historical_parsed_and_rejected
#verify_clean missing_header_recovers
#verify_clean zero_header_conflicts
#verify_clean wider_header_conflicts
#verify_clean empty_is_known
#verify_clean untyped_unknown_is_not_certified
#verify_clean physical_data_exact
#verify_clean emitted_file_checked
end FormalRV.Examples.DataCapacity
