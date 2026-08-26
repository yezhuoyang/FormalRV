/-
  scripts/ProbeG25Steps.lean — SCRATCH PROBE for the g25_steps packet.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.QParam (elabAt)

def dumpBody (nm : String) : IO Unit := do
  match GadgetEnv.find gGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d =>
      IO.println s!"── gadget {nm}  params={d.params}"
      IO.println s!"   body = {repr d.body}"

/-- cost of a call at a big fuel -/
def costOf (nm : String) (args : List GExpr) (env : VarEnv) : String :=
  match Circ.cost? env [] (elabAt gGadgets [] 60 env (Circ.call nm args MapExpr.idM)) with
  | none => "NONE"
  | some c => s!"t={c.t} toff={c.toff} cliff={c.cliff} rot={c.rot} meas={c.meas}"

def main : IO Unit := do
  for nm in ["gLoop2Step", "gUnloop2Step", "gLoop3Step", "gLoop4Step", "gUnloop3Step"] do
    dumpBody nm
  IO.println ""
  IO.println "-- gidneyAddNoCarry(n, 0) --"
  for n in [2,3,4,5,6] do
    IO.println s!"  n={n}: {costOf "gidneyAddNoCarry" [.lit n, .lit 0] []}"
  IO.println "-- addConstNoCarry(W, d, 0) --"
  for W in [3,4,5] do
    for d in [0,1,3,7] do
      IO.println s!"  W={W} d={d}: {costOf "addConstNoCarry" [.lit W, .lit d, .lit 0] []}"
  IO.println "-- conditionalAddPNC(W, flag, p, 0) --"
  for W in [3,4,5] do
    for p in [0,1,3,7] do
      IO.println s!"  W={W} p={p}: {costOf "conditionalAddPNC" [.lit W, .lit 100, .lit p, .lit 0] []}"
  IO.println "-- gidneyForwardProp(m) --"
  for m in [1,2,3,4] do
    IO.println s!"  m={m}: {costOf "gidneyForwardProp" [.lit m] []}"
  IO.println "-- gidneyMeasInteriorRev / FirstRev / LastRev --"
  IO.println s!"  int  i=2: {costOf "gidneyMeasInteriorRev" [.lit 2, .lit 0] []}"
  IO.println s!"  first  : {costOf "gidneyMeasFirstRev" [.lit 0] []}"
  IO.println s!"  last i=2: {costOf "gidneyMeasLastRev" [.lit 2, .lit 0] []}"
  IO.println s!"  finalCx n=4: {costOf "finalCxCascade" [.lit 4] []}"
  IO.println s!"  prepConst W=4 d=7: {costOf "prepConst" [.lit 4, .lit 7] []}"
  IO.println s!"  prepMaskedP W=4 p=7: {costOf "prepMaskedP" [.lit 4, .lit 7, .lit 100] []}"
