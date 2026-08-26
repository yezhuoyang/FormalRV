/-
  scripts/ProbeCxCtrlInPlace.lean — SCRATCH PROBE for the `cx_ctrl` packet (delete when done).

  Prints the PARSED gadget bodies and `resource` lines for `qclaInPlace`, `qclaCtrlInPlace`,
  `qclaCtrlInPlaceStd`, plus the `define` bodies the lines mention.
-/
import FormalRV.Audit.CainXu2026.ProgramProof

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
  | some (_, d) => IO.println s!"── define {nm}\n   params = {repr d.params}\n   body = {repr d.body}"

def main : IO Unit := do
  dumpG "qclaInPlace"
  dumpG "qclaCtrlInPlace"
  dumpG "qclaCtrlInPlaceStd"
  dumpR "qclaInPlace" cxInPlaceReq
  dumpR "qclaCtrlInPlace" cxCtrlInPlaceReq
  dumpR "qclaCtrlInPlaceStd" cxCtrlInPlaceStdReq
  dumpD "ipToff"
  dumpD "ipCliffD"
  dumpD "ctrlToff"
  dumpD "ctrlCliffD"
