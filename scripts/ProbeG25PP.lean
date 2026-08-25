/-
  scripts/ProbeG25PP.lean — SCRATCH PROBE: `powerProduct` / `powerProductRelease` bodies and the
  measured costs of `lookupPP` at small widths.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d => IO.println s!"── gadget {nm}  params={d.params}\n   body = {repr d.body}\n"

def cost (nm : String) (args : List GExpr) (aenv : ArrEnv) : IO Unit := do
  IO.println s!"   cost {nm} {args.map (fun e => e.eval [] [])} = {repr (Circ.cost? [] aenv (FormalRV.QParam.elabAt gGadgets aenv 60 [] (Circ.call nm args MapExpr.idM)))}"

def main : IO Unit := do
  dumpBody "powerProduct"
  dumpBody "powerProductRelease"
  IO.println "── measured (empty table)"
  for k in [1,2,3,4] do
    cost "powerProduct" [.lit k, .lit 0, .lit 100] []
    cost "powerProductRelease" [.lit k, .lit 0, .lit 100, .lit 0] []
    cost "lookupPP" [.lit k, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0] []
  IO.println "── measured (Tanf i = i)"
  let ae : ArrEnv := [("Tanf", fun i => i)]
  for k in [1,2,3] do
    cost "lookupPP" [.lit k, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0] ae
