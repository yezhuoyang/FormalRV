/-
  scripts/ProbeG25Loops.lean — SCRATCH PROBE for the `g25_loops` packet.
  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Measure before pinning.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── gadget {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def dumpDef (nm : String) : IO Unit := do
  match gDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (k, d) =>
      IO.println s!"── define {k}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def main : IO Unit := do
  for g in ["gLoop2", "gUnloop2", "gLoop2Step", "gUnloop2Step",
            "addConstNoCarry", "conditionalAddPNC", "gidneyAddNoCarry",
            "prepConst", "prepMaskedP", "gidneyForwardProp", "finalCxCascade",
            "gidneyFirst", "gidneyInterior", "gidneyMeasInteriorRev",
            "gidneyMeasFirstRev", "gLoop1", "gLoop3", "gLoop4", "gUnloop3",
            "gUnloop3Rounds", "gUnloop3Round", "gUnloop3HalfA", "gUnloop3HalfB"] do
    dumpBody g
  IO.println "======== DEFINES ========"
  for d in ["toffL2", "cliffL2", "toffU2", "cliffU2", "cliffL2Step", "cliffU2Step",
            "cliffAddConstNC", "cliffCondAdd", "cliffAdd", "popCountBelow", "bit"] do
    dumpDef d
