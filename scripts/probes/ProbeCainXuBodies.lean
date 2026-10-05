/-
  scripts/probes/ProbeCainXuBodies.lean — SCRATCH PROBE (delete when done).

  Prints the PARSED gadget bodies of `qclaInitG`, `qclaInitP`, `hadamards` so that the
  `*_defines` pins in `ResourceProof.lean` §6 are transcribed from the parse, not guessed.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

def dumpG (nm : String) : IO Unit := do
  match GadgetEnv.find cxGadgets nm with
  | none => IO.println s!"── {nm}  NOT FOUND"
  | some d => do
    IO.println s!"── {nm}"
    IO.println s!"   params = {repr d.params}"
    IO.println s!"   body   = {repr d.body}"

def main : IO Unit := do
  dumpG "qclaInitG"
  dumpG "qclaInitP"
  dumpG "hadamards"
  dumpG "qclaSumOut"
  dumpG "qclaSumIn"
  dumpG "qclaNotB"
  dumpG "qclaMask"
  dumpG "qclaFanout"
