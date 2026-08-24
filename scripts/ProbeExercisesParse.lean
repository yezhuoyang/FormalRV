/-  **DO THE COMPILED ARTIFACTS PARSE?**  The compiler writes `FormalRV/QEC/Exercises/*.qec`; this
    asks the READER what it thinks of them, and reports the FIRST refusal verbatim per file.

    ⚠ "It was written" is not "it is an artifact".  A `.qec` the reader refuses is text, and the
    whole point of owner ruling 1a — the file is first class, Lean only parses it — is that the
    parse is what makes it real.  So the compiler's own output is held to the same reader the
    hand-written corpus is held to. -/
import FormalRV.QParamQEC.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC

def emitted : List String :=
  [ "01_primer", "10_DJ", "20_Grover", "30_MeasAdder", "ex_DJ", "ex_MeasAdder"
  , "cuccaro", "gidney", "modmult" ]

def main : IO Unit := do
  let mut ok := 0
  for nm in emitted do
    let p := s!"FormalRV/QEC/Exercises/{nm}.qec"
    let t ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
    match File.parseQecFile t with
    | .ok _   => IO.println s!"{nm}: ✔ PARSES"; ok := ok + 1
    | .error e => IO.println s!"{nm}: ✗ {e.take 130}"
  IO.println ""
  IO.println s!"--- {ok}/{emitted.length} emitted artifacts parse back ---"
