/-
  scripts/ProbeCxQppmBind.lean — does `CainXu2026.qppm` still bind, at the SAME counts?
  Run before and after the AXIS-2 `define` correction.
-/
import FormalRV.QParamSpecPPM.FromQppm

open FormalRV.QParamPPM

qppm_file_def cxQppm from "FormalRV/Audit/CainXu2026/CainXu2026.qppm"

def main : IO Unit := do
  IO.println s!"CainXu2026.qppm : {cxQppm.gadgets.length} gadgets, {cxQppm.specs.length} spec blocks"
  IO.println "QPPM BIND OK"
