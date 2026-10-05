/-
  scripts/probes/ProbeCxProgramReach.lean — SCRATCH PROBE (delete when done).

  Answers ONE question for the `cainxu2026` whole-program column: which gadgets between the program
  and the already-priced leaves still refuse to price, and is `cainxu2026` itself even a `cxGadgets`
  entry (i.e. is `Circ.call "cainxu2026" …` a subject at all)?
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.ProgramProof

def present (nm : String) : IO Unit :=
  match GadgetEnv.find cxGadgets nm with
  | none => IO.println s!"   {nm}: ABSENT from cxGadgets"
  | some d => IO.println s!"   {nm}: present, {d.params.length} params"

def main : IO Unit := do
  IO.println "── is the PROGRAM a gadget?"
  present "cainxu2026"
  IO.println "── the chain under `cainxu2026`"
  for nm in ["cxModExp", "cxMultiplication", "cxMultiplyAdd", "cxLaAt", "cxLaRunwayAt",
             "cxUnlookup", "cxPhaseFixup", "unaryQROMSegCoh", "powerProduct",
             "powerProductRelease", "maskedPhaseFlips", "copyWindowTo", "cxIQFT",
             "cxIQFTRead"] do
    present nm
  IO.println s!"── total gadgets in cxGadgets = {cxGadgets.length}"
