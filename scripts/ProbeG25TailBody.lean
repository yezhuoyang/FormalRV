/-
  scripts/ProbeG25TailBody.lean — SCRATCH PROBE.
  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Dump `tailAfterPrimes` / `gApproxModexp` bodies
  and the `define`s their `resource` lines name, before writing any `rfl` pin.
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
  for nm in ["toffTail", "measTail", "cliffTail",
             "toffL1", "measL1", "cliffL1", "toffVent", "cliffVent",
             "toffL4", "measL4", "cliffL4",
             "toffApprox", "measApprox", "cliffApprox"] do
    dumpDef nm
  for nm in ["tailAfterPrimes", "gApproxModexp", "gLoop4", "gPrimes"] do
    dumpGad nm
