/-  A PROBE, not a product: lower ONE `.qppm` and print what comes out.
    ⚠ The point is to find out whether the path RUNS at all — nothing here is a check. -/
import FormalRV.QParamQEC.Lower
import FormalRV.QParamQEC.Render
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC FormalRV.QParamPPM

def main : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg "FormalRV/PPM/Examples/ex_DJ.qppm"
  match Parser.parseFile src with
  | .error e => IO.println s!"PARSE FAILED: {e}"
  | .ok f =>
    IO.println s!"parsed: {f.gadgets.length} gadgets, params {f.params}"
    match lowerBody f.gadgets 3 f.prog with
    | .error e => IO.println s!"LOWER REFUSED: {e}"
    | .ok prog => IO.println s!"LOWERED OK. QECProg.nodes = {FormalRV.QEC.Kernel.QECProg.nodes prog}"
