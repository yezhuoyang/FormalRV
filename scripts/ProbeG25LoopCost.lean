/-
  scripts/ProbeG25LoopCost.lean — SCRATCH PROBE: MEASURE the elaborated cost of the adder chain
  and of `gLoop2Step`/`gLoop2`, before writing any pin.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.QParam (elabAt)

def idm : MapExpr := .gen (.var "#i")

def shot (nm : String) (fuel : Nat) (args : List GExpr) : IO Unit := do
  let c := elabAt gGadgets [] fuel [] (Circ.call nm args idm)
  match Circ.cost? [] [] c with
  | none => IO.println s!"  {nm} {args.length} args @fuel {fuel} : NONE"
  | some x => IO.println s!"  {nm}{args.map (fun e => e.eval [] [])} : t={x.t} toff={x.toff} cliff={x.cliff} rot={x.rot} meas={x.meas}"

def main : IO Unit := do
  IO.println "== gidneyForwardProp(nSeg) =="
  for n in [1,2,3,4,5] do shot "gidneyForwardProp" 60 [.lit n]
  IO.println "== finalCxCascade(n) =="
  for n in [2,3,4] do shot "finalCxCascade" 60 [.lit n]
  IO.println "== gidneyMeasInteriorRev / FirstRev =="
  shot "gidneyMeasInteriorRev" 60 [.lit 2, .lit 0]
  shot "gidneyMeasFirstRev" 60 [.lit 0]
  IO.println "== gidneyAddNoCarry(N, 0) =="
  for n in [2,3,4,5,6] do shot "gidneyAddNoCarry" 60 [.lit n, .lit 0]
  IO.println "== prepConst(W,d) =="
  shot "prepConst" 60 [.lit 5, .lit 21]
  shot "prepConst" 60 [.lit 5, .lit 31]
  IO.println "== prepMaskedP(W,p,flag) =="
  shot "prepMaskedP" 60 [.lit 5, .lit 21, .lit 100]
  IO.println "== addConstNoCarry(W,d,cb) =="
  shot "addConstNoCarry" 60 [.lit 5, .lit 21, .lit 0]
  IO.println "== conditionalAddPNC(W,flag,p,cb) =="
  shot "conditionalAddPNC" 60 [.lit 5, .lit 100, .lit 21, .lit 0]
  IO.println "== gLoop2Step(n, cl, modulus, dlogBase, cb) =="
  for n in [2,3,4,5] do shot "gLoop2Step" 60 [.lit n, .lit 2, .lit 3, .lit 0, .lit 0]
  IO.println "== gUnloop2Step =="
  for n in [2,3,4,5] do shot "gUnloop2Step" 60 [.lit n, .lit 2, .lit 3, .lit 0, .lit 0]
  IO.println "== gLoop2(D, cl, modulus, dlogBase, cb) =="
  for d in [5,6,7] do shot "gLoop2" 80 [.lit d, .lit 2, .lit 3, .lit 0, .lit 0]
  IO.println "== gUnloop2 =="
  for d in [5,6,7] do shot "gUnloop2" 80 [.lit d, .lit 2, .lit 3, .lit 0, .lit 0]
