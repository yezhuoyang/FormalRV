import FormalRV.Examples.FrameTraversal.Inputs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV

def main : IO Unit := do
  for (name, transformed) in Examples.FrameTraversal.inputs do
    let original ← FormalRV.ProgramSource.readText s!"FormalRV/Examples/PublicCalls/{name}.sysprog"
    let preamble := (original.splitOn "\ngadget ").head!
    let output := preamble ++ "\n" ++ QParamSys.Parser.prettyFile transformed ++ "\n"
    FormalRV.ProgramSource.writeText s!"FormalRV/Examples/FrameTraversal/{name}.sysprog" output
