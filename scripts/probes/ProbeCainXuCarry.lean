/-
  scripts/probes/ProbeCainXuCarry.lean — SCRATCH PROBE (delete when done).

  Prints the PARSED gadget bodies AND the parsed `resource` lines of the QCLA carry-tree family so
  that §15's `*_defines` pins and parse pins are transcribed from the parse, not guessed.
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

def main : IO Unit := do
  dumpG "qclaPLevel"
  dumpG "qclaGLevel"
  dumpG "qclaCLevel"
  dumpG "qclaPRounds"
  dumpG "qclaPRoundsInv"
  dumpG "qclaGRounds"
  dumpG "qclaGRoundsInv"
  dumpG "qclaCRounds"
  dumpG "qclaCRoundsInv"
  dumpG "qclaCarry"
  dumpG "qclaCarryInv"
  dumpG "qclaCompute"
  dumpG "qclaComputeInv"
  dumpG "qclaOutOfPlace"
  dumpG "qclaInPlace"
  dumpG "qclaCtrlInPlace"
  dumpG "qclaInPlaceStd"
  dumpG "qclaOutOfPlaceStd"
  dumpG "qclaCtrlInPlaceStd"
  dumpG "qclaPieceAdd"
  dumpG "qclaRunwayAdd"
  dumpG "qclaPieceAddC"
  dumpG "qclaRunwayAddC"
  dumpR "qclaCarry" cxCarryReq
  dumpR "qclaCarryInv" cxCarryInvReq
  dumpR "qclaCompute" cxComputeReq
  dumpR "qclaComputeInv" cxComputeInvReq
  dumpR "qclaOutOfPlace" cxOutOfPlaceReq
  dumpR "qclaInPlace" cxInPlaceReq
  dumpR "qclaCtrlInPlace" cxCtrlInPlaceReq
  dumpR "qclaInPlaceStd" cxInPlaceStdReq
  dumpR "qclaOutOfPlaceStd" cxOutOfPlaceStdReq
  dumpR "qclaCtrlInPlaceStd" cxCtrlInPlaceStdReq
  dumpR "qclaPieceAdd" cxPieceAddReq
  dumpR "qclaRunwayAdd" cxRunwayAddReq
  dumpR "qclaPieceAddC" cxPieceAddCReq
  dumpR "qclaRunwayAddC" cxRunwayAddCReq
