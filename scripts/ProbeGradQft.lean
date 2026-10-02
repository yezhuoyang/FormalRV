/- scripts/ProbeGradQft.lean — SCRATCH PROBE for the g25_grad packet. -/
import FormalRV.Audit.Gidney2025.Resource.Logical.Summary.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Audit.Gidney2025.ResourceProof

qparmspec_def pGrad from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gGradientPrep"
qparmspec_def pQft from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gQftMeasure"

def dump (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"── {nm}   ({b.resource.length} resource keys)  binders={repr b.binders}"
  for (k, v) in b.resource do
    IO.println s!"     {repr k}  ↦  {repr v}"

def main : IO Unit := do
  dump "gGradientPrep" pGrad
  IO.println ""
  dump "gQftMeasure" pQft
  IO.println ""
  for nm in ["toffQft", "measQft", "cliffQft", "cliffGrad", "rzIndex"] do
    match gDefs.find? (fun d => d.1 == nm) with
    | none => IO.println s!"{nm}: absent"
    | some (_, d) => IO.println s!"── define {nm} params={d.params} second={d.second}
     {repr d.body}"
