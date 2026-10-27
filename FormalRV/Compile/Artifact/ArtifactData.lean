import Lean.Elab.Command

/-!
# The `artifact_data` command for generated plan declarations

Generated plan declarations need kernel checking, but their large terms do not need editor-reference
indexes. This module defines the command `artifact_data` (elaborated by `elabArtifactData`), which scopes
the metadata setting to each generated declaration; ordinary proofs retain their normal editor
information. It delegates all elaboration to Lean.
-/

namespace FormalRV.Compile.ArtifactData
open Lean Lean.Elab Lean.Elab.Command

syntax (name := artifactData) "artifact_data " command : command

@[command_elab artifactData]
def elabArtifactData : CommandElab := fun stx => do
  match stx with
  | `(artifact_data $cmd:command) => withEnableInfoTree false (elabCommand cmd)
  | _ => throwUnsupportedSyntax

end FormalRV.Compile.ArtifactData
