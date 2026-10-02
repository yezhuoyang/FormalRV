import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.CainXu2026.ProgramProof

def main : IO Unit := do
  for nm in ["toffRelocAdder", "cliffRelocAdder", "popCount", "bit"] do
    match cxDefs.find? (fun p => p.1 == nm) with
    | none => IO.println s!"── {nm}: NOT FOUND"
    | some (k, d) => IO.println s!"── {k} params={d.params} second={d.second}\n     body={repr d.body}"
