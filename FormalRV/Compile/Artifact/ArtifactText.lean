import Lean.Elab.Command
import FormalRV.QParamSpec.Core.ProgramSource

/-!
# Embedding artifact text as character lists

This module defines commands that embed fresh UTF-8 artifact contents as explicit character-list strings:
`artifact_text_def`, `artifact_string_def`, `artifact_chunked_text_def`, `artifact_chunked_literal_def`,
`artifact_proof_literal_def` and `artifact_proof_text_def`. The subsequent association theorem is kernel
checked; these commands make no parsing or semantic claim. Re-run the containing Lean file directly after
external artifact changes, since Lake does not track arbitrary file reads.
-/

namespace FormalRV.Compile.ArtifactText

open Lean Lean.Elab Lean.Elab.Command

syntax (name := artifactTextDef) "artifact_text_def " ident " from " str : command

@[command_elab artifactTextDef]
def elabArtifactTextDef : CommandElab := fun stx => do
  match stx with
  | `(artifact_text_def $nm:ident from $path:str) =>
    let bytes ← liftM (m := IO) (FormalRV.ProgramSource.readBytes path.getString)
    let some text := String.fromUTF8? bytes
      | throwError "artifact_text_def: invalid UTF-8 in {path.getString}"
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := (← getCurrNamespace) ++ nm.getId
        levelParams := []
        type := mkConst ``String
        value := mkApp (mkConst ``String.ofList) (toExpr text.toList)
        hints := .abbrev
        safety := .safe })
      Lean.enableRealizationsForConst ((← getCurrNamespace) ++ nm.getId)
  | _ => throwUnsupportedSyntax

/-- Embed large UTF-8 artifacts as kernel string literals to avoid linear character-list
expression depth. This shares the file-read trust boundary of `artifact_text_def`; neither
command proves parsing or the association between text and an exported syntax tree. -/
syntax (name := artifactStringDef) "artifact_string_def " ident " from " str : command

@[command_elab artifactStringDef]
def elabArtifactStringDef : CommandElab := fun stx => do
  match stx with
  | `(artifact_string_def $nm:ident from $path:str) =>
    let bytes ← liftM (m := IO) (FormalRV.ProgramSource.readBytes path.getString)
    let some text := String.fromUTF8? bytes
      | throwError "artifact_string_def: invalid UTF-8 in {path.getString}"
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := (← getCurrNamespace) ++ nm.getId
        levelParams := []
        type := mkConst ``String
        value := toExpr text
        hints := .abbrev
        safety := .safe })
      Lean.enableRealizationsForConst ((← getCurrNamespace) ++ nm.getId)
  | _ => throwUnsupportedSyntax

/-- Reflect UTF-8 text as a balanced concatenation of lists of at most 256 Unicode scalars.
This represents the same file bytes as `artifact_text_def`, without a linear-depth term. -/
def chunkedText (s : String) : Expr :=
  let chars := s.toList.toArray
  let count := (chars.size + 255) / 256
  let leaf (lo hi : Nat) :=
    mkApp (mkConst ``String.ofList) (toExpr (chars.extract (lo * 256) (hi * 256)).toList)
  let rec balanced : Nat → Nat → Nat → Expr
    | 0, lo, hi => leaf lo hi
    | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then leaf lo hi
      else
        let mid := lo + (hi - lo) / 2
        mkApp2 (mkConst ``String.append) (balanced fuel lo mid) (balanced fuel mid hi)
  balanced count 0 count

syntax (name := artifactChunkedTextDef) "artifact_chunked_text_def " ident " from " str : command
syntax (name := artifactChunkedLiteralDef) "artifact_chunked_literal_def " ident " := " str : command

-- Certificate text needs kernel reduction, but not executable bytecode for thousands
-- of character constructors. These variants retain the identical safe definition.
syntax (name := artifactProofLiteralDef) "artifact_proof_literal_def " ident " := " str : command
syntax (name := artifactProofTextDef) "artifact_proof_text_def " ident " from " str : command

-- Keep the character tree inside one `String.ofList`: a reader can then erase
-- UTF-8 construction with a single `String.toList_ofList` rewrite.
private def proofText (s : String) : Expr :=
  let chars := s.toList.toArray
  let count := (chars.size + 255) / 256
  let leaf (lo hi : Nat) := toExpr (chars.extract (lo * 256) (hi * 256)).toList
  let rec balanced : Nat → Nat → Nat → Expr
    | 0, lo, hi => leaf lo hi
    | fuel + 1, lo, hi =>
      if hi ≤ lo + 1 then leaf lo hi
      else
        let mid := lo + (hi - lo) / 2
        mkApp3 (mkConst ``List.append [Level.zero]) (mkConst ``Char)
          (balanced fuel lo mid) (balanced fuel mid hi)
  mkApp (mkConst ``String.ofList) (balanced count 0 count)

private def addProofText (name : Name) (text : String) : CoreM Unit := do
  Lean.addDecl (.defnDecl {
    name := name
    levelParams := []
    type := mkConst ``String
    value := proofText text
    hints := .abbrev
    safety := .safe })
  modifyEnv (Lean.addNoncomputable · name)
  Lean.enableRealizationsForConst name

@[command_elab artifactProofLiteralDef]
def elabArtifactProofLiteralDef : CommandElab := fun stx => do
  match stx with
  | `(artifact_proof_literal_def $nm:ident := $value:str) =>
    liftTermElabM <| addProofText ((← getCurrNamespace) ++ nm.getId) value.getString
  | _ => throwUnsupportedSyntax

@[command_elab artifactProofTextDef]
def elabArtifactProofTextDef : CommandElab := fun stx => do
  match stx with
  | `(artifact_proof_text_def $nm:ident from $path:str) =>
    let bytes ← liftM (m := IO) (FormalRV.ProgramSource.readBytes path.getString)
    let some text := String.fromUTF8? bytes
      | throwError "artifact_proof_text_def: invalid UTF-8 in {path.getString}"
    liftTermElabM <| addProofText ((← getCurrNamespace) ++ nm.getId) text
  | _ => throwUnsupportedSyntax

@[command_elab artifactChunkedLiteralDef]
def elabArtifactChunkedLiteralDef : CommandElab := fun stx => do
  match stx with
  | `(artifact_chunked_literal_def $nm:ident := $value:str) =>
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := (← getCurrNamespace) ++ nm.getId
        levelParams := []
        type := mkConst ``String
        value := chunkedText value.getString
        hints := .abbrev
        safety := .safe })
      Lean.enableRealizationsForConst ((← getCurrNamespace) ++ nm.getId)
  | _ => throwUnsupportedSyntax

@[command_elab artifactChunkedTextDef]
def elabArtifactChunkedTextDef : CommandElab := fun stx => do
  match stx with
  | `(artifact_chunked_text_def $nm:ident from $path:str) =>
    let bytes ← liftM (m := IO) (FormalRV.ProgramSource.readBytes path.getString)
    let some text := String.fromUTF8? bytes
      | throwError "artifact_chunked_text_def: invalid UTF-8 in {path.getString}"
    liftTermElabM do
      Lean.addAndCompile (.defnDecl {
        name := (← getCurrNamespace) ++ nm.getId
        levelParams := []
        type := mkConst ``String
        value := chunkedText text
        hints := .abbrev
        safety := .safe })
      Lean.enableRealizationsForConst ((← getCurrNamespace) ++ nm.getId)
  | _ => throwUnsupportedSyntax

end FormalRV.Compile.ArtifactText
