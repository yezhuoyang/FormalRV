import Lean
import FormalRV.QParamSpec.Core.ProgramSource

/-!
# The `program_str` term elaborator for program stages

This module defines the term elaborator `program_str "path"`, the program-stage form of `include_str`. It
resolves the path against the directory of the file being elaborated, as `include_str` does, and reads it
with `ProgramSource.readText`, so a stage folder yields its listed sources joined and a single file
yields its text.
-/

open Lean Elab Term in
elab "program_str " s:str : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "program_str: the current file has no directory"
  let text ← FormalRV.ProgramSource.readText (dir / s.getString)
  return mkStrLit text
