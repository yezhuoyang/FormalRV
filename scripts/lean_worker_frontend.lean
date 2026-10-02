import Lean

/-! Run the unchanged Lean frontend on a dedicated worker. On Windows, --tstack configures
worker stacks; the command-line reporter normally runs on the smaller main-thread stack.
Kernel checking, diagnostics, module identity and export all use the standard frontend at
trust level zero. A failed check returns a nonzero exit code and is never exported. -/
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [source, output] := args
    | IO.eprintln "usage: lean --run scripts/lean_worker_frontend.lean SOURCE OUTPUT"
      return 2
  initSearchPath (← getBuildDir)
  let task ← IO.asTask (prio := .dedicated) do
    -- A second frontend invocation needs the same initializer startup as the CLI.
    -- Imports run on this worker before elaboration; the main thread only waits.
    enableInitializersExecution
    let name ← moduleNameOfFileName source none
    let content ← IO.FS.readFile source
    let result ← Elab.runFrontend content {} source name 0 (some output)
    return if result.isSome then (0 : UInt32) else 1
  IO.ofExcept task.get
