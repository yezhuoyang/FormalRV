/-
  scripts/ProbeG25OnePrimeBody.lean — SCRATCH PROBE.
  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Dump `gOnePrime` / `gPrimes` / `gApproxModexp`
  bodies, the program body, and the `define`s their `resource` lines name, before writing
  any `rfl` pin.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

qparmspec_defs oDefs from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
prog_env oGad from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

def dumpDef (nm : String) : IO Unit := do
  match oDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (_, d) =>
      IO.println s!"── define {nm}  params={d.params} second={d.second}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def dumpGad (nm : String) : IO Unit := do
  match GadgetEnv.find oGad nm with
  | none => IO.println s!"── gadget {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── gadget {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def main : IO Unit := do
  for nm in ["gOnePrime", "gPrimes", "gApproxModexp"] do
    dumpGad nm
  IO.println "════════ DEFINES ════════"
  for nm in ["toffOnePrime", "measOnePrime", "cliffOnePrime",
             "toffApprox", "measApprox", "cliffApprox", "pAt"] do
    dumpDef nm
