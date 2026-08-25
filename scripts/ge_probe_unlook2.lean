/-
  scripts/ge_probe_unlook2.lean — ⚠ PROBE, NOT A SHIPPED COLUMN.

  Prints the PARSED `resource` lists of the six open GE2021 blocks and the PARSED bodies of every
  `define` they reach, so the `*_resource_is_the_parse` and `*_lookup` pins in `ResourceProof.lean`
  are TRANSCRIBED FROM THE PARSE.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace GeProbeUnlook2

open FormalRV.QParamSpec.QParamSpec

qparmspec_defs qDefs from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

qparmspec_def rUnlook from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "ge2021Unlookup"
qparmspec_def rLaRunway from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gLaRunwayAt"
qparmspec_def rLaRwAt from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gLaRwAtLoaded"
qparmspec_def rMulAdd from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gMultiplyAddRwLoaded"
qparmspec_def rModExp from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gModExpIdealLoaded"
qparmspec_def rTop from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "ge2021Ideal"

#eval IO.println s!"== ge2021Unlookup ==\n{repr rUnlook.resource}"
#eval IO.println s!"== gLaRunwayAt ==\n{repr rLaRunway.resource}"
#eval IO.println s!"== gLaRwAtLoaded ==\n{repr rLaRwAt.resource}"
#eval IO.println s!"== gMultiplyAddRwLoaded ==\n{repr rMulAdd.resource}"
#eval IO.println s!"== gModExpIdealLoaded ==\n{repr rModExp.resource}"
#eval IO.println s!"== ge2021Ideal ==\n{repr rTop.resource}"

def showDef (nm : String) : IO Unit := do
  match qDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"-- {nm}: NOT FOUND"
  | some (_, d) => IO.println s!"-- {nm}\nparams := {repr d.params}\nbody := {repr d.body}\n"

#eval showDef "halfLo"
#eval showDef "halfHi"
#eval showDef "toffPhaseup"
#eval showDef "czUnlookup"
#eval showDef "cliffUnlookup"
#eval showDef "measUnlookup"
#eval showDef "cliffPPRelease"
#eval showDef "measPPRelease"
#eval showDef "toffLookupAdd"
#eval showDef "cliffLookupAdd"
#eval showDef "measLookupAdd"
#eval showDef "toffLaChain"
#eval showDef "measLaChain"
#eval showDef "cliffLaChain"
#eval showDef "zoneStride"

end GeProbeUnlook2
