/-
  Emit the human-readable parametric programs used by the accompanying note.

  Run from the repository root:

    lake env lean --run latexNotes/parametric/EmitPrettyPrograms.lean

  The outputs are intentionally produced by the repository printers.  They are not
  hand-written Lean constructor dumps.
-/
import FormalRV.QEC.Parametric.Render
import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.ShorIndexed
import FormalRV.System.Compile

open FormalRV.QEC.Parametric

private def noteStyle : BoardStyle :=
  { patch := "q", d := 27 }

/- `listings` is deliberately used by the note for keyword highlighting.  It is
   eight-bit oriented, so the generated note inputs use the printers' ASCII
   spelling of the same tokens.  No program structure is changed. -/
private def ascii (s : String) : String :=
  let s := s.replace "·" "*"
  let s := s.replace "π" "pi"
  let s := s.replace "—" "--"
  let s := s.replace "→" "->"
  let s := s.replace "≠" "!="
  let s := s.replace "═" "="
  let s := s.replace "★" "*"
  let s := s.replace "⚠" "!"
  let s := s.replace "↔" "<->"
  let s := s.replace "↦" "|->"
  s.replace "∘" "o"

def main : IO Unit := do
  let source := render noteStyle ["R", "N", "A", "T"]
    FormalRV.QEC.Kernel.ShorIndexed.shorI
  let kernel := FormalRV.QEC.Kernel.QECProg.pretty 0
    (FormalRV.QEC.Kernel.Compile.compileK
      FormalRV.QEC.Kernel.ShorD25.flatLayout (.lit 27)
      FormalRV.QEC.Kernel.ShorIndexed.shorI)
  let system := FormalRV.System.SysProg.SysProg.pretty
    (FormalRV.System.Compile.sched 27 10 1
      FormalRV.QEC.Kernel.ShorIndexed.shorI)
  let vanilla <- IO.FS.readFile "FormalRV/Shor/Program/SHOR_PROGRAM.md"
  let ge2021 <- IO.FS.readFile "FormalRV/Shor/Program/PROGRAM_GE2021_EXACT.txt"
  let gidney2025 <- IO.FS.readFile "FormalRV/Shor/Program/PROGRAM_GIDNEY2025_EXACT.txt"
  IO.FS.writeFile "latexNotes/parametric/cainxu_qec.pretty" (ascii source ++ "\n")
  IO.FS.writeFile "latexNotes/parametric/cainxu_kernel.pretty" (ascii kernel ++ "\n")
  IO.FS.writeFile "latexNotes/parametric/cainxu_system.pretty" (ascii system ++ "\n")
  IO.FS.writeFile "latexNotes/parametric/vanilla_shor.pretty" (ascii vanilla)
  IO.FS.writeFile "latexNotes/parametric/ge2021.pretty" (ascii ge2021)
  IO.FS.writeFile "latexNotes/parametric/gidney2025.pretty" (ascii gidney2025)
