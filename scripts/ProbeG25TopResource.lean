/- scripts/ProbeG25TopResource.lean — SCRATCH PROBE: dump `spec gidney2025`'s `resource` list. -/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
open FormalRV.QParamSpec.QParamSpec
qparmspec_def rTopReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidney2025"
def main : IO Unit := do
  IO.println s!"unit = {rTopReq.unit}"
  for (k, e) in rTopReq.resource do
    IO.println s!"── {repr k}"
    IO.println s!"{repr e}"
    IO.println ""
