/-
  scripts/ProbeG25PPBodies.lean — SCRATCH PROBE (agent: lookupPP column).
  Dumps the parsed bodies of `powerProduct`, `powerProductRelease`, `lookupPP` and the parsed
  `resource` block of `lookupPP`, so the `*_defines` / `*_resource_is_the_parse` pins can be
  written as `rfl` against the REAL parse rather than guessed.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d => IO.println s!"── gadget {nm}  params={d.params}\n   body = {repr d.body}\n"

def dumpDef (nm : String) : IO Unit := do
  match gDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (_, d) => IO.println s!"── define {nm} params={d.params}\n   body = {repr d.body}\n"

def main : IO Unit := do
  dumpBody "powerProduct"
  dumpBody "powerProductRelease"
  dumpBody "lookupPP"
  dumpDef "cliffLk"
  dumpDef "cliffPPTotal"
  dumpDef "cxTable"
  dumpDef "toffLk"
  dumpDef "popCountBelow"
