/-
  scripts/lean_checks/ParseOneProg.lean — parse one `.prog` and report, for fast iteration on a new file.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/ParseOneProg.lean <path>

  ⚠ REPORTS BOTH DOORS.  `parseFile` is the raw grammar; `parseChecked` additionally runs
  `checkFile` and `resolveRecArgs`.  A file can pass the first and be REFUSED by the second — that
  is how `GE2021` ships an artifact nothing can bind (`prog_def` goes through `parseChecked`).
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamSpec.Core

def main (args : List String) : IO Unit := do
  match args with
  | [] => IO.println "usage: ParseOneProg <path/to/file.prog>"
  | p :: _ =>
    let src ← SourceLoad.loadProg p
    match Exercise.Parser.parseFile src with
    | .error e => IO.println s!"✗ parseFile REFUSED: {e}"
    | .ok f =>
      IO.println s!"✓ parseFile OK — {f.gadgets.length} gadgets, {f.programs.length} programs, \
{f.specs.length} spec blocks"
      for s in f.specs do IO.println s!"    spec `{s.unit}`"
      match Exercise.Parser.parseChecked src with
      | .error e => IO.println s!"✗ parseChecked REFUSED: {e}"
      | .ok _    => IO.println s!"✓ parseChecked OK — bindable by `prog_def`"
