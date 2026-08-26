/-
  scripts/ProbeG25Prime.lean — SCRATCH PROBE for the `g25_prime` packet.

  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Measure `gOnePrime` / `gApproxModexp` /
  `tailAfterPrimes`'s `resource` lists, their gadget BODIES, and the `define`s their lines
  name, before writing a single `rfl` pin against them.
-/
import FormalRV.Audit.Gidney2025.Columns.g25_prime

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.Audit.Gidney2025.Columns.Prime

def dump (nm : String) (b : SpecBlock) : IO Unit := do
  IO.println s!"── {nm}   ({b.resource.length} resource keys)  binders={b.binders.length}"
  for (k, v) in b.resource do
    IO.println s!"     {repr k}  ↦  {repr v}"
  IO.println s!"   qWidth = {repr b.qWidth}"
  IO.println ""

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── gadget {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def dumpDef (nm : String) : IO Unit := do
  match gDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (_, d) =>
      IO.println s!"── define {nm}  params={d.params} second={d.second}"
      IO.println s!"   body = {repr d.body}"
      IO.println ""

def main : IO Unit := do
  dump "gOnePrime" gOnePrimeReq
  dump "gApproxModexp" gApproxReq
  dump "tailAfterPrimes" gTailReq
  dumpBody "gOnePrime"
  dumpBody "gApproxModexp"
  dumpBody "tailAfterPrimes"
  dumpBody "gPrimes"
  IO.println "════════ DEFINES ════════"
  dumpDef "toffOnePrime"
  dumpDef "measOnePrime"
  dumpDef "cliffOnePrime"
  dumpDef "toffApprox"
  dumpDef "measApprox"
  dumpDef "cliffApprox"
  dumpDef "toffTail"
  dumpDef "measTail"
  dumpDef "cliffTail"
