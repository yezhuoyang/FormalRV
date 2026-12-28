/-
Write the example system programs whose registers are moved by a frame traversal.

For each pair of `Examples.FrameTraversal.inputs` (`parallel`, `decoder_limited`, `slow_decoder`)
the program takes the text before the first gadget from
`FormalRV/Examples/PublicCalls/NAME.sysprog`, appends the printed form of the moved program, and
writes `FormalRV/Examples/FrameTraversal/NAME.sysprog`. It overwrites these files. The tests of the
written programs are listed in `FormalRV/Examples/FrameTraversal/README.md`.

Run: lake env lean --run scripts/emitters/export_frame_traversal.lean
-/
import FormalRV.Examples.FrameTraversal.Inputs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV

def main : IO Unit := do
  for (name, transformed) in Examples.FrameTraversal.inputs do
    let original ← FormalRV.ProgramSource.readText s!"FormalRV/Examples/PublicCalls/{name}.sysprog"
    let preamble := (original.splitOn "\ngadget ").head!
    let output := preamble ++ "\n" ++ QParamSys.Parser.prettyFile transformed ++ "\n"
    FormalRV.ProgramSource.writeText s!"FormalRV/Examples/FrameTraversal/{name}.sysprog" output
