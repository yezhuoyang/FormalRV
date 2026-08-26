/-
  scripts/ProbeG25Cost.lean — SCRATCH PROBE (agent, 2026-08-25).

  MEASURE what `Circ.cost?` actually charges the remaining Gidney2025 gadgets, before writing any
  `resource`-column theorem about them.  The `define`d spec formulas are re-implemented in ℕ here
  ONLY as a cross-check; the arbiter for the circuit half is `Circ.cost?` on the elaborate.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.QParam (elabAt)

def costOf (fuel : Nat) (nm : String) (args : List Nat) : String :=
  let ge := args.map (fun n => GExpr.lit n)
  match Circ.cost? [] [] (elabAt gGadgets [] fuel [] (Circ.call nm ge MapExpr.idM)) with
  | none => "NONE"
  | some c => s!"t={c.t} toff={c.toff} cliff={c.cliff} rot={c.rot} meas={c.meas}"

def popCountBelow (n a : Nat) : Nat := (List.range n).foldl (fun s i => s + (a >>> i) % 2) 0
def cliffAdd (n : Nat) : Nat := 12*n - 13
def cliffCmp (n : Nat) : Nat := 11*n - 3
def cliffBack (bits p : Nat) : Nat := 2*popCountBelow (bits+1) p + 12*bits + 2
def cliffCondAdd (W p : Nat) : Nat := 2*popCountBelow W p + 12*W - 13
def cliffAddConstNC (W d : Nat) : Nat := 2*popCountBelow W d + 12*W - 13

def row (label : String) (fuel : Nat) (nm : String) (args : List Nat) (note : String) : IO Unit :=
  IO.println s!"   {label}: {costOf fuel nm args}   {note}"

def main : IO Unit := do
  IO.println "── gidneyCompare(n, cb=0)  [spec: toff n, t 7n, meas n, cliff cliffCmp(n)=11n-3]"
  for n in [2,3,4,5,6] do
    row s!"n={n}" 40 "gidneyCompare" [n, 0] s!"cliffCmp={cliffCmp n}"
  IO.println ""
  IO.println "── gidneyAddNoCarry(n, cb=0)  [define cliffAdd(n) = 12n-13]"
  for n in [2,3,4,5,6] do
    row s!"n={n}" 40 "gidneyAddNoCarry" [n, 0] s!"cliffAdd={cliffAdd n}"
  IO.println ""
  IO.println "── gidneyAddMeasured(n, cb=0)"
  for n in [2,3,4,5] do
    row s!"n={n}" 40 "gidneyAddMeasured" [n, 0] ""
  IO.println ""
  IO.println "── gidneyForward(n)"
  for n in [2,3,4,5] do
    row s!"n={n}" 40 "gidneyForward" [n] ""
  IO.println ""
  IO.println "── gidneyMeasReverse(n, cb=0)"
  for n in [2,3,4,5] do
    row s!"n={n}" 40 "gidneyMeasReverse" [n, 0] ""
  IO.println ""
  IO.println "── conditionalAddPNC(W, flag=100, p, cb=0)"
  for wp in [(3,5),(4,9),(5,21)] do
    let (w, p) := wp
    row s!"W={w} p={p}" 40 "conditionalAddPNC" [w, 100, p, 0] s!"cliffCondAdd={cliffCondAdd w p}"
  IO.println ""
  IO.println "── addConstNoCarry(W, d, cb=0)"
  for wp in [(3,5),(4,9),(5,21)] do
    let (w, d) := wp
    row s!"W={w} d={d}" 40 "addConstNoCarry" [w, d, 0] s!"cliffAddConstNC={cliffAddConstNC w d}"
  IO.println ""
  IO.println "── gidneyModAddBack(bits, p, cb=0)  [spec: toff bits, t 7bits, meas bits+1, cliff cliffBack]"
  for bp in [(2,5),(3,9),(4,21),(5,33)] do
    let (b, p) := bp
    row s!"bits={b} p={p}" 40 "gidneyModAddBack" [b, p, 0] s!"cliffBack={cliffBack b p}"
  IO.println ""
  IO.println "── gGradientPrep(g, gradBase=0)"
  for g in [1,2,3,4,5,6] do
    row s!"g={g}" 40 "gGradientPrep" [g, 0] ""
  IO.println ""
  IO.println "── powerProduct(k, addrBase=0, ppBase=64)"
  for k in [1,2,3,4] do
    row s!"k={k}" 40 "powerProduct" [k, 0, 64] ""
  IO.println ""
  IO.println "── powerProductRelease(k, 0, 64, cb=0)"
  for k in [1,2,3,4] do
    row s!"k={k}" 40 "powerProductRelease" [k, 0, 64, 0] ""
  IO.println ""
  IO.println "── gLoop2Step(n, cl=2, modulus=7, dlogBase=0, cb=0)"
  for n in [3,4,5] do
    row s!"n={n}" 40 "gLoop2Step" [n, 2, 7, 0, 0] ""
  IO.println ""
  IO.println "── gUnloop2Step(n, cl=2, modulus=7, dlogBase=0, cb=0)"
  for n in [3,4,5] do
    row s!"n={n}" 40 "gUnloop2Step" [n, 2, 7, 0, 0] ""
