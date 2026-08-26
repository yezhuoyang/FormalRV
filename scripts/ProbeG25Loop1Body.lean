/-
  scripts/ProbeG25Loop1Body.lean — SCRATCH PROBE (agent: gLoop1 column).
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d => IO.println s!"── gadget {nm}  params={d.params}\n   body = {repr d.body}\n"

def dumpDef (nm : String) : IO Unit := do
  match gDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some (_, d) => IO.println s!"── define {nm} params={d.params}\n   body = {repr d.body}\n"

def main : IO Unit := do
  dumpBody "gLoop1"
  dumpDef "toffL1"
  dumpDef "measL1"
  dumpDef "cliffL1"
  IO.println "── measured gLoop1 at W1=2, w1=2, m=4, D=3, Tanf i = i"
  let ae : ArrEnv := [("Tanf", fun i => i)]
  let c := Circ.cost? [] ae (FormalRV.QParam.elabAt gGadgets ae 80 []
    (Circ.call "gLoop1"
      [.lit 2, .lit 2, .lit 4, .lit 3, .lit 0, .lit 10, .lit 40, .lit 50, .lit 0, .lit 0]
      MapExpr.idM))
  IO.println (repr c)
