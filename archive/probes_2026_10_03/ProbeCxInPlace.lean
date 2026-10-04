/-
  scripts/ProbeCxInPlace.lean — SCRATCH PROBE (delete when done).
  Dumps the parse of `qclaInPlace` / `qclaInPlaceStd` and the `ipToff` / `ipCliffD` defines.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.CainXu2026.ProgramProof

def dumpG (nm : String) : IO Unit := do
  match GadgetEnv.find cxGadgets nm with
  | none => IO.println s!"── {nm}  NOT FOUND"
  | some d => do
    IO.println s!"── {nm}"
    IO.println s!"   params = {repr d.params}"
    IO.println s!"   body   = {repr d.body}"

def dumpR (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"── resource {nm}"
  IO.println s!"   {repr b.resource}"

def dumpD (nm : String) : IO Unit := do
  match cxDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}  NOT FOUND"
  | some p => IO.println s!"── define {nm} = {repr p.2.params} / {repr p.2.second} / {repr p.2.body}"

#eval dumpG "qclaInPlace"
#eval dumpG "qclaInPlaceStd"
#eval dumpR "qclaInPlace" cxInPlaceReq
#eval dumpR "qclaInPlaceStd" cxInPlaceStdReq
#eval dumpD "ipToff"
#eval dumpD "ipCliffD"
