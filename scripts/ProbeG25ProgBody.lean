/-
  scripts/ProbeG25ProgBody.lean — SCRATCH PROBE: dump `gidney2025`'s PROGRAM circuit and the
  three `Qft` defines its `resource` line names.  ⚠ NOT A DELIVERABLE.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

qparmspec_defs pDefs from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
prog_def pProgC from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"

def dumpDef (nm : String) : IO Unit := do
  match pDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (_, d) =>
      IO.println s!"── define {nm}  params={d.params} second={d.second}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def main : IO Unit := do
  IO.println "── program gidney2025 body"
  IO.println s!"{repr pProgC}"
  IO.println ""
  IO.println "════════ DEFINES ════════"
  for nm in ["toffQft", "measQft", "cliffQft", "cliffGrad"] do
    dumpDef nm
