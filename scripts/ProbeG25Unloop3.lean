/-
  scripts/ProbeG25Unloop3.lean — SCRATCH PROBE for §30 (`gUnloop3`).
  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Dump the five `gUnloop3*` bodies and the three
  `define`s `spec gUnloop3`'s `resource` line names, BEFORE writing any `rfl` pin.
  ⚠ NEVER HAND-TRANSCRIBE A BODY — this dump is what the `rfl` pins are checked back against.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

qparmspec_defs pDefs from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
prog_env pGad from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

def dumpDef (nm : String) : IO Unit := do
  match pDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (_, d) =>
      IO.println s!"── define {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def dumpGad (nm : String) : IO Unit := do
  match GadgetEnv.find pGad nm with
  | none => IO.println s!"── gadget {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── gadget {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def main : IO Unit := do
  for nm in ["toffU3", "measU3", "cliffU3", "toffU3Step", "measU3Step", "cliffU3Step",
             "toffVent", "cliffVent", "cliffPPTotal", "czVent"] do
    dumpDef nm
  for nm in ["gUnloop3HalfA", "gUnloop3HalfB", "gUnloop3Round", "gUnloop3Rounds",
             "gUnloop3"] do
    dumpGad nm
