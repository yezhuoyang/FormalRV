import FormalRV.QParamPPM.ScopedCalls
import FormalRV.QParamSpecPPM.FromQppm
import FormalRV.QParamPPM.Render

open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM FormalRV.Shor.Program.GateLang

qppm_file_def dj from "FormalRV/Examples/DJ/DJ.qppm"
qppm_file_def grover from "FormalRV/Examples/Grover/Grover.qppm"

def pieces : QParamPPMAST → List QParamPPMAST
  | .app a b => pieces a ++ pieces b
  | p => [p]

def main : IO Unit := do
  for (name, f) in [("DJ", dj), ("Grover", grover)] do
    match inlineCallsScoped f.gadgets 1024 f.prog with
    | none => IO.println s!"{name}: REFUSED"
    | some (p, w) =>
        IO.println s!"{name} anc width: {w.pretty}"
        IO.println s!"{name} record(n=3,k=1): {(ToCirc.mWidth p).eval [("n", 3), ("k", 1)] []}"
        IO.println s!"{name} anc(n=3,k=1): {w.eval [("n", 3), ("k", 1)] []}"
        if name == "DJ" then
          for (piece, i) in (pieces p).zipIdx do
            IO.println s!"piece {i}: {(toString (repr piece)).take 130}"
