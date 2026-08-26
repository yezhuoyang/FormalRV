/-
  scripts/ProbeG25Defs.lean — SCRATCH PROBE.

  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Dump the `define` bodies the vent columns need, off the
  parse, before writing any `rfl` pin against them.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

open FormalRV.QParamSpec.QParamSpec

qparmspec_defs pDefs from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

def dumpDef (nm : String) : IO Unit := do
  match pDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some (_, d) =>
      IO.println s!"── define {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def main : IO Unit := do
  for nm in ["toffVent", "czVent", "cliffVent", "cliffPPTotal", "cliffCmp", "cliffAdd",
             "toffL4Step", "measL4Step", "cliffL4Step",
             "toffL4", "measL4", "cliffL4",
             "toffU3Step", "measU3Step", "cliffU3Step"] do
    dumpDef nm
