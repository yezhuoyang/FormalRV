import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringStructure
import FormalRV.Examples.CompilerExport.LocalFile

/-! The existing structural certifier accepts the generated file for every source parameter
and fuel. Replay and global scope success come from lowering proofs, not finite evaluation. -/
namespace FormalRV.CompilerExportTests.LocalFileStructure

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation LocalLowering LocalSequence LocalSequenceFixture
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem actions_checked (i : Nat) :
    (GuardedTargetExecution.atoms (LocalFile.tree i)).all
      (DynamicFileStructure.checkAction cfg.code 5 place inventory) = true := by
  change (GuardedTargetExecution.atoms (LocalFile.tree 0)).all
    (DynamicFileStructure.checkAction cfg.code 5 place inventory) = true
  decide +kernel

theorem structurally_accepted (i fuel loopBudget : Nat) :
    (DynamicFileStructure.certify source LocalFile.generated (environment i) 5 place inventory
      loopBudget fuel (result.items.length + 1)).isOk = true := by
  apply (LocalFile.constructed i fuel).structural_complete (LocalFile.header i) rfl rfl rfl
    5 place inventory loopBudget
  · decide +kernel
  · exact certificate.structural.rank.2
  · exact certificate.structural.rank.1
  · exact certificate.structural.physicalLayout
  · exact actions_checked i

#verify_clean actions_checked
#verify_clean structurally_accepted

end FormalRV.CompilerExportTests.LocalFileStructure
