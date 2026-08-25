/-
  scripts/ProbeG25Loop34.lean — SCRATCH PROBE for the ten remaining Gidney2025 columns.

  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Dump the gadget bodies, the `define` bodies and the
  `resource` lists before writing any `rfl` pin against them.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

namespace Probe

qparmspec_def pL3StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop3Step"
qparmspec_def pL3Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop3"
qparmspec_def pL4StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop4Step"
qparmspec_def pL4Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop4"
qparmspec_def pU3StepReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop3Step"
qparmspec_def pU3Req from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop3"
qparmspec_def pTailReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "tailAfterPrimes"

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── gadget {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def dumpRes (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"══ spec {nm}  ({b.resource.length} keys)"
  for (k, v) in b.resource do
    IO.println s!"     {repr k}  ↦  {repr v}"
  IO.println ""

def dumpDef (nm : String) : IO Unit := do
  match gDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (_, d) =>
      IO.println s!"── define {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def run : IO Unit := do
  dumpRes "gLoop3Step" pL3StepReq
  dumpRes "gLoop3" pL3Req
  dumpRes "gLoop4Step" pL4StepReq
  dumpRes "gLoop4" pL4Req
  dumpRes "gUnloop3Step" pU3StepReq
  dumpRes "gUnloop3" pU3Req
  dumpRes "tailAfterPrimes" pTailReq
  dumpDef "toffL3Step"
  dumpDef "measL3Step"
  dumpDef "cliffL3Step"
  dumpDef "toffL3"
  dumpDef "measL3"
  dumpDef "cliffL3"
  dumpDef "toffL4"
  dumpDef "measL4"
  dumpDef "cliffL4"
  dumpDef "toffL4Step"
  dumpDef "measL4Step"
  dumpBody "gLoop4"
  dumpBody "gLoop3"

end Probe

def main : IO Unit := Probe.run
