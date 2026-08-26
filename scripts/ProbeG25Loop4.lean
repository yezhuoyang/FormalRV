/-
  scripts/ProbeG25Loop4.lean — SCRATCH PROBE.

  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Dump the bodies of `gLoop4Step`, `gLoop4`,
  `gUnloop3Step`, `gUnloop3` and `maskedPhaseFlips` off the parse before writing any `rfl` pin.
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

def main : IO Unit := do
  dumpBody "maskedPhaseFlips"
  dumpBody "gLoop4Step"
  dumpBody "gLoop4"
