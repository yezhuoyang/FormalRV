/-
  scripts/ProbeG25Leaves2.lean — SCRATCH PROBE #2.  Nail the clifford divergence to a CAUSE.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.QParam (elabAt)

qparmspec_def gCmpReq  from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidneyCompare"
qparmspec_def gBackReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidneyModAddBack"
qparmspec_def gLkppReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "lookupPP"

def dump (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"── {nm}  ({b.resource.length} keys)  binders={repr b.binders}"
  for (k, v) in b.resource do
    IO.println s!"     {repr k}  ↦  {repr v}"

#eval dump "gidneyCompare" gCmpReq
#eval dump "gidneyModAddBack" gBackReq
#eval dump "lookupPP" gLkppReq

def dumpDef (nm : String) : IO Unit :=
  match gDefs.find? (fun d => d.name == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some d => IO.println s!"── define {nm} params={d.params}  body={repr d.body}"

#eval dumpDef "cliffCmp"
#eval dumpDef "cliffBack"
#eval dumpDef "cliffLk"
#eval dumpDef "toffLk"
#eval dumpDef "cliffPPTotal"
#eval dumpDef "cxTable"
#eval dumpDef "popCountBelow"
#eval dumpDef "bit"
