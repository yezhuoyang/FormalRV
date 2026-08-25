/-
  scripts/ProbeG25Qft.lean — SCRATCH PROBE: the `gQftMeasure` / `gQftStage` bodies and the
  `cliffQft` / `measQft` / `toffQft` / `cliffGrad` `define`s.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

def dumpDef (nm : String) : IO Unit := do
  match gDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (k, d) => IO.println s!"── define {k}  params={d.params}\n   body = {repr d.body}\n"

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d => IO.println s!"── gadget {nm}  params={d.params}\n   body = {repr d.body}\n"

def main : IO Unit := do
  dumpBody "gQftStage"
  dumpBody "gQftMeasure"
  dumpDef "toffQft"
  dumpDef "measQft"
  dumpDef "cliffQft"
  dumpDef "cliffGrad"
  dumpDef "cliffAdd"
