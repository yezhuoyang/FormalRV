/-
  scripts/ge_probe_unlook.lean — ⚠ PROBE, NOT A SHIPPED COLUMN.

  Prints the PARSED bodies of the five gadgets `ge2021Unlookup`'s column descends through, plus the
  four downstream composites, so the `*_defines` pins in `ResourceProof.lean` are TRANSCRIBED FROM
  THE PARSE and not retyped from the `.prog` source text.

  ⚠ Imports nothing from `Audit/GidneyEkera2021/` — it re-reads the `.prog` itself.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace GeProbeUnlook

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

prog_env pGadgets from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

def show1 (nm : String) : IO Unit := do
  match GadgetEnv.find pGadgets nm with
  | none => IO.println s!"### {nm}: NOT FOUND"
  | some d =>
      IO.println s!"### {nm}"
      IO.println s!"params := {repr d.params}"
      IO.println s!"body := {repr d.body}"
      IO.println ""

#eval show1 "powerProductRelease"
#eval show1 "ge2021UnlookPhaseup"
#eval show1 "ge2021Unlookup"
#eval show1 "gLaRunwayAt"
#eval show1 "gLaRwAtLoaded"
#eval show1 "gMultiplyAddRwLoaded"
#eval show1 "gMultiplicationRwLoaded"
#eval show1 "gModExpIdealLoaded"

end GeProbeUnlook
