/-
  scripts/ProbeG25Remaining.lean — SCRATCH PROBE for the remaining Gidney2025 resource columns.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

qparmspec_def rL2  from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop2"
qparmspec_def rU2  from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gUnloop2"
qparmspec_def rL3S from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gLoop3Step"
qparmspec_def rLPP from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "lookupPP"
qparmspec_def rQft from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gQftMeasure"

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
  dump "gLoop2" rL2
  dump "gUnloop2" rU2
  dump "lookupPP" rLPP
  dump "gQftMeasure" rQft
  IO.println ""
  dumpBody "gLoop2"
  dumpBody "gUnloop2"
  dumpBody "lookupPP"
  dumpBody "gQftMeasure"
