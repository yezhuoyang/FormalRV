/-
  scripts/ProbeG25Specs.lean — SCRATCH PROBE (agent, 2026-08-25).
  Dump the parsed `resource` lists of the Gidney2025 blocks that are still open.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.Gidney2025.ResourceProof

qparmspec_def pGrad from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gGradientPrep"
qparmspec_def pCmp from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidneyCompare"
qparmspec_def pBack from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gidneyModAddBack"
qparmspec_def pQft from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gQftMeasure"
qparmspec_def pLkPP from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "lookupPP"

def dump (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"── {nm}   ({b.resource.length} keys)  binders={b.binders.length}"
  for (k, v) in b.resource do
    IO.println s!"     {repr k}  ↦  {repr v}"
  IO.println ""

def main : IO Unit := do
  dump "gGradientPrep" pGrad
  dump "gidneyCompare" pCmp
  dump "gidneyModAddBack" pBack
  dump "gQftMeasure" pQft
  dump "lookupPP" pLkPP
