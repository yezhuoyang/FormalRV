import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

prog_env fGadgets from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
qparmspec_def fCoset from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cosetPrepFromZero"

def dumpBody (nm : String) : IO Unit :=
  match GadgetEnv.find fGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d => IO.println s!"── {nm} params={d.params}\n     body={repr d.body}"

def main : IO Unit := do
  dumpBody "cosetPrepFromZero"
  dumpBody "mulFromLowConst"
  dumpBody "mulAccConstLow"
  dumpBody "mulInPlaceConst"

