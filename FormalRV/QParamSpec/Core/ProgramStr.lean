import Lean
import FormalRV.QParamSpec.Core.ProgramSource

/-
  FormalRV.QParamSpec.Core.ProgramStr — `program_str "path"`, the program-stage form of `include_str`.

  `include_str` reads one file and cannot follow a stage folder (owner decision 2026-10-01).  `program_str`
  resolves its path the same way, against the directory of the file being elaborated, and reads it with
  `ProgramSource.readText`: a folder's listed sources joined, or a single file's text.

  No `sorry`, no `axiom`, no `native_decide`.
-/

open Lean Elab Term in
elab "program_str " s:str : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "program_str: the current file has no directory"
  let text ← FormalRV.ProgramSource.readText (dir / s.getString)
  return mkStrLit text
