/-
  scripts/ProbeG25Leaves.lean — SCRATCH PROBE for the `g25_leaves` packet.

  ⚠ AN OBLIGATION'S SHAPE IS THE PARSE.  Measure `gidneyCompare` / `gidneyModAddBack` / `lookupPP`
  before writing a single `rfl` pin, AND cross-check the `resource` line against the walk.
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

/-- cost of the elaborated call at a big fuel. -/
def costOf (nm : String) (args : List GExpr) (env : VarEnv) (fuel : Nat) : String :=
  match Circ.costN? 0 env [] (elabAt gGadgets [] fuel env (Circ.call nm args MapExpr.idM)) with
  | none => "REFUSED"
  | some c => s!"t={c.t} toff={c.toff} cliff={c.cliff} rot={c.rot} meas={c.meas}"

def main : IO Unit := do
  dumpBody "gidneyCompare"
  dumpBody "gidneyModAddBack"
  dumpBody "lookupPP"
  dumpBody "gidneyForward"
  dumpBody "gidneyMeasReverse"
  dumpBody "gidneyAddNoCarry"
  dumpBody "conditionalAddPNC"
  dumpBody "prepMaskedP"
  dumpBody "gidneyMeasFirstRev"
  dumpBody "gidneyMeasInteriorRev"
  dumpBody "gidneyMeasLastRev"
  dumpBody "gidneyForwardProp"
  dumpBody "gidneyFirst"
  dumpBody "gidneyInterior"
  dumpBody "gidneyLast"
  dumpBody "finalCxCascade"
  IO.println ""
  IO.println "=== gidneyCompare(n, cb=0) : expect toff=n t=7n meas=n cliff=cliffCmp(n)=11n-3 ==="
  for n in [2,3,4,5,6] do
    IO.println s!"  n={n}  11n-3={11*n-3}   {costOf "gidneyCompare" [.lit n, .lit 0] [] 60}"
  IO.println ""
  IO.println "=== gidneyModAddBack(bits, p, cb=0) : expect toff=bits meas=bits+1 cliff=2*pc(bits+1,p)+12*bits+2 ==="
  for bits in [1,2,3,4,5] do
    for p in [3,5,7] do
      let pc := (List.range (bits+1)).foldl (fun a i => a + (p >>> i) % 2) 0
      IO.println s!"  bits={bits} p={p}  pc={pc} pred={2*pc+12*bits+2}   {costOf "gidneyModAddBack" [.lit bits, .lit p, .lit 0] [] 60}"
  IO.println ""
  IO.println "=== leaves ==="
  IO.println s!"  gidneyForward(4)      {costOf "gidneyForward" [.lit 4] [] 40}"
  IO.println s!"  gidneyMeasReverse(4,0){costOf "gidneyMeasReverse" [.lit 4, .lit 0] [] 40}"
  IO.println s!"  gidneyAddNoCarry(4,0) {costOf "gidneyAddNoCarry" [.lit 4, .lit 0] [] 40}"
  IO.println s!"  gidneyAddNoCarry(5,0) {costOf "gidneyAddNoCarry" [.lit 5, .lit 0] [] 40}"
  IO.println s!"  conditionalAddPNC(4,10,5,0) {costOf "conditionalAddPNC" [.lit 4, .lit 10, .lit 5, .lit 0] [] 40}"
  IO.println s!"  prepMaskedP(4,5,10)   {costOf "prepMaskedP" [.lit 4, .lit 5, .lit 10] [] 40}"
  IO.println s!"  gidneyMeasFirstRev(0) {costOf "gidneyMeasFirstRev" [.lit 0] [] 40}"
  IO.println s!"  gidneyMeasInteriorRev(2,0) {costOf "gidneyMeasInteriorRev" [.lit 2, .lit 0] [] 40}"
  IO.println s!"  gidneyMeasLastRev(2,0) {costOf "gidneyMeasLastRev" [.lit 2, .lit 0] [] 40}"
  IO.println ""
  IO.println "=== lookupPP(a, W, addrBase, ppBase, posBase, posStride, tOff, cb) ==="
  for a in [1,2,3] do
    IO.println s!"  a={a} toffLk={2^a - a - 1}   {costOf "lookupPP" [.lit a, .lit 4, .lit 200, .lit 300, .lit 0, .lit 3, .lit 0, .lit 0] [] 60}"
  IO.println s!"  powerProduct(3,200,300) {costOf "powerProduct" [.lit 3, .lit 200, .lit 300] [] 40}"
  IO.println s!"  powerProductRelease(3,200,300,0) {costOf "powerProductRelease" [.lit 3, .lit 200, .lit 300, .lit 0] [] 40}"
