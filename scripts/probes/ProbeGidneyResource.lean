/-
  scripts/probes/ProbeGidneyResource.lean — SCRATCH PROBE.

  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Measure the `resource` lists and the gadget bodies before
  writing a `rfl` pin against them.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Summary.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

def dump (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"── {nm}   ({b.resource.length} resource keys)"
  for (k, v) in b.resource do
    IO.println s!"     {repr k}  ↦  {repr v}"

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── gadget {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"

def main : IO Unit := do
  dump "cxCascade" gCxCascadeReq
  dump "scatterBand" gScatterBandReq
  dump "mxDescending" gMxDescReq
  dump "mzDescending" gMzDescReq
  dump "ventCorrectAt" gVentCorrectReq
  IO.println ""
  dumpBody "cxCascade"
  dumpBody "scatterBand"
  dumpBody "mxDescending"
  dumpBody "mzDescending"
  dumpBody "ventCorrectAt"
