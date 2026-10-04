import FormalRV.Examples.AutomaticRenaming.Source
import FormalRV.Compile.Source.LoopRenaming

namespace FormalRV.Examples.AutomaticRenaming
open FormalRV.QParamPPM

def expectedProbeRenaming : QParamPPMAST → QParamPPMAST
  | .forRange name lo hi body =>
      .forRange "qecLoop0" lo hi (body.substE [(name, .var "qecLoop0")])
  | body => body

/-- Compare the actual OCaml snapshots, rather than a separately transcribed renamed program. -/
theorem actual_renaming :
    renamedSource.gadgets.map PPMGadget.body =
      originalSource.gadgets.map (fun g ↦ expectedProbeRenaming g.body) := by
  decide +kernel

theorem one_source_gadget : originalSource.gadgets.length = 1 := rfl

theorem generated_name_fresh : "qecLoop0" ∉ originalSource.params ++
    originalSource.gadgets.flatMap (fun g ↦ g.params ++ g.body.scalarNames) := by
  decide +kernel

theorem metadata_preserved : originalSource.params = renamedSource.params ∧
    originalSource.progBody = renamedSource.progBody ∧
    originalSource.witnessDecl = renamedSource.witnessDecl ∧
    originalSource.progQubits = renamedSource.progQubits ∧
    originalSource.progBits = renamedSource.progBits := by
  decide +kernel

#verify_clean actual_renaming
#verify_clean one_source_gadget
#verify_clean generated_name_fresh
#verify_clean metadata_preserved
end FormalRV.Examples.AutomaticRenaming
