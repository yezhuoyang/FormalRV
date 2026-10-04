import Lean.Elab.Command

/-! Generated plan declarations need kernel checking, but their large terms do not need
editor-reference indexes. Scope the metadata setting to each generated declaration; ordinary
proofs retain their normal editor information. This delegates all elaboration to Lean. -/
namespace FormalRV.Compile.ArtifactData
open Lean Lean.Elab Lean.Elab.Command

syntax (name := artifactData) "artifact_data " command : command

@[command_elab artifactData]
def elabArtifactData : CommandElab := fun stx => do
  match stx with
  | `(artifact_data $cmd:command) => withEnableInfoTree false (elabCommand cmd)
  | _ => throwUnsupportedSyntax

end FormalRV.Compile.ArtifactData
