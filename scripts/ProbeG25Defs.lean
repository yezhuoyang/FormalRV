/-
  scripts/ProbeG25Defs.lean — SCRATCH PROBE: the `define` bodies behind the Σ-shaped resource lines.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025.ResourceProof

def dumpDef (nm : String) : IO Unit := do
  match gDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (k, d) =>
      IO.println s!"── define {k}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def main : IO Unit := do
  dumpDef "toffL2"
  dumpDef "cliffL2"
  dumpDef "toffU2"
  dumpDef "cliffU2"
  dumpDef "toffLk"
  dumpDef "cliffLk"
  dumpDef "cliffPPTotal"
  dumpDef "cxTable"
  dumpDef "popCountBelow"
