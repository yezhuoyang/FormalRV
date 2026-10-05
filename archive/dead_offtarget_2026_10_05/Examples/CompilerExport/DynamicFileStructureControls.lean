import FormalRV.Compile.FileCertificate.DynamicFileStructure
import FormalRV.Examples.CompilerExport.DynamicReplayControls

/-! The common structural producer checks an actual compiler-exported complete guarded file.
These controls assert structural/code/layout facts, without asserting full quantum certification. -/
namespace FormalRV.CompilerArtifactTests.DynamicFileStructureControls

open FormalRV.Compile GuardedOverwriteModel

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_accepted :
    (DynamicFileStructure.certify GuardedOverwrite.source GuardedOverwrite.target {}
      2 place inventory 128 8 128).isOk = true := by decide +kernel

theorem out_of_bounds_refused :
    (DynamicFileStructure.certify GuardedOverwrite.source GuardedOverwrite.target {}
      1 place inventory 128 8 128).isOk = false := by decide +kernel

theorem aliases_refused :
    (DynamicFileStructure.certify GuardedOverwrite.source GuardedOverwrite.target {}
      2 (fun _ _ ↦ 0) inventory 128 8 128).isOk = false := by decide +kernel

theorem missing_inventory_refused :
    (DynamicFileStructure.certify GuardedOverwrite.source GuardedOverwrite.target {}
      2 place [] 128 8 128).isOk = false := by decide +kernel

theorem short_record_header_refused :
    (DynamicFileStructure.certify GuardedOverwrite.source
      { GuardedOverwrite.target with progC := some (.lit 0) } {}
      2 place inventory 128 8 128).isOk = false := by decide +kernel

theorem short_physical_header_refused :
    (DynamicFileStructure.certify GuardedOverwrite.source
      { GuardedOverwrite.target with progAnc := some (.lit 0) } {}
      2 place inventory 128 8 128).isOk = false := by decide +kernel

theorem missing_header_refused :
    (DynamicFileStructure.certify GuardedOverwrite.source
      { GuardedOverwrite.target with progQ := none } {}
      2 place inventory 128 8 128).isOk = false := by decide +kernel

theorem overlapping_partial_records_refused :
    DynamicFileScope.checkBands 6 [(0, 4), (2, 6)] = false := by decide +kernel

theorem reversed_band_refused :
    DynamicFileScope.checkBands 6 [(4, 2)] = false := by decide +kernel

#verify_clean actual_accepted
#verify_clean out_of_bounds_refused
#verify_clean aliases_refused
#verify_clean missing_inventory_refused
#verify_clean short_record_header_refused
#verify_clean short_physical_header_refused
#verify_clean missing_header_refused
#verify_clean overlapping_partial_records_refused
#verify_clean reversed_band_refused

end FormalRV.CompilerArtifactTests.DynamicFileStructureControls
