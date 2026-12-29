/-
Run the environment linters of Batteries and Mathlib on the library.

Loads `FormalRV.Targets.All`, runs the linters below on every declaration of the `FormalRV` modules
and prints each finding with its module and line. It exits with 1 if there is a finding.

It reads compiled modules, so the target must be built first; the run then takes about half a
minute. These linters are not in the list:

* `docBlame` and `defsWithUnderscore`: many definitions have no docstring or keep the underscore of
  the paper's or the program's own name.
* `unusedArguments`: about 500 theorems have a hypothesis that their proof does not use.
* `structureInType`: the certificates of `FormalRV/Compile` have propositions as fields, and the
  checkers return them as data (`Option Certificate`).

Run: lake lint
-/
import Batteries.Linter
import Lean

open Lean Core Batteries.Linter

/-- The linters that the library passes. -/
def linterNames : List Name :=
  [`simpNF, `simpComm, `synTaut, `unusedHavesSuffices, `impossibleInstance, `nonClassInstance,
   `subsetDotNotationLinter, `deprecatedNoSince, `tacticDocs, `tacticAlt]

/-- The declarations of the `FormalRV` modules. -/
def libraryDeclarations (env : Environment) : Array Name :=
  (env.header.moduleNames.zip env.header.moduleData).foldl (init := #[]) fun found (name, data) ↦
    if name.getRoot == `FormalRV then found ++ data.constNames else found

/-- Run the linters and return the number of findings. -/
def lintLibrary : CoreM Nat := do
  let env ← getEnv
  let declarations := libraryDeclarations env
  let linters ← getChecks (slow := true) (runOnly := some linterNames) (runAlways := none)
  if declarations.isEmpty || linters.size != linterNames.length then
    throwError "{declarations.size} declarations, {linters.size} of {linterNames.length} linters"
  let mut findings := 0
  for (linter, messages) in ← lintCore declarations linters do
    for (name, message) in messages.toArray do
      if ← isAutoDecl name then continue
      findings := findings + 1
      let line := (← findDeclarationRanges? name).map (·.range.pos.line)
      IO.println s!"{linter.name}: {(← findModuleOf? name).getD .anonymous}:{line.getD 0}: {name}"
      IO.println s!"  {← message.toString}"
  IO.println s!"{declarations.size} declarations, {linters.size} linters, {findings} findings"
  return findings

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[`FormalRV.Targets.All, `Batteries.Linter] {} (trustLevel := 1024)
    (loadExts := true) (leakEnv := true)
  let context := { fileName := "", fileMap := default, options := {} }
  let (findings, _) ← lintLibrary.toIO context { env }
  return if findings == 0 then 0 else 1
