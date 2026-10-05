/-
  scripts/probes/ProbeCxRunway.lean — SCRATCH PROBE (delete when done).

  Prints the PARSED gadget bodies, the parsed `resource` lines and the `define` records the
  `cx_runway` packet needs, so every pin below is TRANSCRIBED FROM THE PARSE.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.CainXu2026.ProgramProof

def dumpG (nm : String) : IO Unit := do
  match GadgetEnv.find cxGadgets nm with
  | none => IO.println s!"── GADGET {nm}  NOT FOUND"
  | some d => do
    IO.println s!"── GADGET {nm}"
    IO.println s!"   params = {repr d.params}"
    IO.println s!"   body   = {repr d.body}"

def dumpR (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"── RESOURCE {nm}"
  IO.println s!"   {repr b.resource}"

def dumpD (nm : String) : IO Unit := do
  match cxDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── DEFINE {nm}  NOT FOUND"
  | some (k, d) =>
      IO.println s!"── DEFINE {nm} (key {k})"
      IO.println s!"   params = {repr d.params}  second = {repr d.second}"
      IO.println s!"   body   = {repr d.body}"

def main : IO Unit := do
  dumpG "qclaPieceAdd"
  dumpG "qclaRunwayAdd"
  dumpG "qclaPieceAddC"
  dumpG "qclaRunwayAddC"
  dumpR "qclaPieceAdd" cxPieceAddReq
  dumpR "qclaRunwayAdd" cxRunwayAddReq
  dumpR "qclaPieceAddC" cxPieceAddCReq
  dumpR "qclaRunwayAddC" cxRunwayAddCReq
  dumpR "qclaInPlace" cxInPlaceReq
  dumpD "ipToff"
  dumpD "ipCliffD"
  dumpD "toffRunwayQ"
  dumpD "cliffRunwayQ"
  dumpD "pieceCount"
  dumpD "ceilDiv"
  dumpD "regWidth"
