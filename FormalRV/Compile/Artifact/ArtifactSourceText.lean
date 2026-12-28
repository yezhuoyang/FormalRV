import FormalRV.Compile.Artifact.ArtifactRead
import FormalRV.Compile.Artifact.ArtifactLines
import Lean.Elab.Command

/-!
# Source-line manifests as data

This module defines the command `artifact_source_lines_def` (`elabArtifactSourceLinesDef`), which
reifies an intermediate source-line manifest as data. The command supplies no theorem: the
certificate must separately prove both the text-to-lines and the lines-to-source equalities.
-/

namespace FormalRV.Compile.ArtifactSourceText
open Lean Lean.Elab Lean.Elab.Command

syntax (name := artifactSourceLinesDef) "artifact_source_lines_def " ident " := " str : command

@[command_elab artifactSourceLinesDef]
def elabArtifactSourceLinesDef : CommandElab := fun stx => do
  match stx with
  | `(artifact_source_lines_def $nm:ident := $value:str) =>
    -- This is only a proposed manifest. `source_lines_checked` independently checks
    -- it against the original reader, so a reflection error cannot certify a file.
    let significant := (value.getString.toList.splitOn '\n').filterMap fun line ↦
      let content := ((line.takeWhile (· != '#')).reverse.dropWhile
        ArtifactSurface.whitespace).reverse
      if content.all ArtifactSurface.whitespace then none else some content
    let rows := ArtifactRead.executableLines false (significant.map fun cs ↦
      let n := (cs.takeWhile (· == ' ')).length
      (n, cs.drop n))
    liftTermElabM do
      let name := (← getCurrNamespace) ++ nm.getId
      Lean.addDecl (.defnDecl {
        name := name
        levelParams := []
        type := mkConst ``ArtifactRead.Lines
        value := toExpr rows
        hints := .abbrev
        safety := .safe })
      modifyEnv (Lean.addNoncomputable · name)
      Lean.enableRealizationsForConst name
  | _ => throwUnsupportedSyntax

end FormalRV.Compile.ArtifactSourceText
