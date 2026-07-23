/-
  FormalRV.Codegen.GateQasmDemo — STANDALONE demo that WRITES the example QASM programs
  (and small truth tables) to `C:/tmp/qasm_demo/`.  It has a file-writing `#eval` (so it
  is NOT part of the umbrella `lake build` — elaborating it performs file I/O and fails
  if the target directory does not exist); run it on demand with:

      lake env lean FormalRV/Codegen/GateQasmDemo.lean

  The emitters themselves and their faithfulness theorems live in the build-checked
  `Codegen/GateQasm.lean`; this file only renders the worked examples.
-/
import FormalRV.Codegen.GateQasm

namespace FormalRV.Codegen

open FormalRV.Framework
open FormalRV.BQAlgo

def demos : List (String × Gate) :=
  [ ("swap01",    qubit_swap 0 1),
    ("toffoli",   Gate.CCX 0 1 2),
    ("addconst3", addConstGate 3 5),
    ("modadd",    modAddConstGate 2 3 1),
    ("modmult",   modMultConstGate 2 3 2 2) ]

#eval show IO Unit from do
  let dir := "C:/tmp/qasm_demo/"
  for (name, g) in demos do
    let w := widthOf g
    IO.FS.writeFile (dir ++ name ++ ".qasm") (toQasm g true w)
    IO.FS.writeFile (dir ++ name ++ ".ccx.qasm") (toQasm g false w)
    if w ≤ 3 then
      let tt := (List.range (2 ^ w)).map (fun x => toString x ++ " " ++ toString (permAt w g x))
      IO.FS.writeFile (dir ++ name ++ ".tt")
        (toString w ++ "\n" ++ String.intercalate "\n" tt ++ "\n")
    IO.println s!"emitted {name}: width={w} gcount={Gate.gcount g} tcount={Gate.tcount g}"

end FormalRV.Codegen
