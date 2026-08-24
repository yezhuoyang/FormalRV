/-  A CENSUS, not a check: run the lowering over every `.qppm` in the corpus and report, per file,
    whether it lowers and — when it refuses — the REASON, verbatim.
    ⚠ Nothing here establishes correctness. It establishes REACH. -/
import FormalRV.QParamQEC.Lower
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC FormalRV.QParamPPM

def corpus : List String :=
  [ "FormalRV/PPM/Examples/01_primer.qppm"
  , "FormalRV/PPM/Examples/10_DJ.qppm"
  , "FormalRV/PPM/Examples/20_Grover.qppm"
  , "FormalRV/PPM/Examples/30_MeasAdder.qppm"
  , "FormalRV/PPM/Examples/40_Lookup.qppm"
  , "FormalRV/PPM/Examples/ex_DJ.qppm"
  , "FormalRV/PPM/Examples/ex_Grover.qppm"
  , "FormalRV/PPM/Examples/ex_Lookup.qppm"
  , "FormalRV/PPM/Examples/ex_MeasAdder.qppm"
  , "FormalRV/PPM/Examples/cuccaro.qppm"
  , "FormalRV/PPM/Examples/gidney.qppm"
  , "FormalRV/PPM/Examples/modmult.qppm"
  , "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm"
  , "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm" ]

def main : IO Unit := do
  let mut ok := 0
  let mut bad := 0
  for p in corpus do
    let nm := ((p.splitOn "/").getLastD p)
    try
      let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
      match Parser.parseFile src with
      | .error e => IO.println s!"{nm}: PARSE FAILED: {e.take 90}"; bad := bad + 1
      | .ok f =>
        match lowerBody f.gadgets 3 f.prog with
        | .error e => IO.println s!"{nm}: REFUSED: {e.take 150}"; bad := bad + 1
        | .ok prog =>
            IO.println s!"{nm}: OK  nodes={FormalRV.QEC.Kernel.QECProg.nodes prog}  gadgets={f.gadgets.length}"
            ok := ok + 1
    catch e => IO.println s!"{nm}: IO: {e}"; bad := bad + 1
  IO.println s!"--- lowered {ok} / {ok + bad} ---"
