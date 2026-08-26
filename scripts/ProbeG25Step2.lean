/- scripts/ProbeG25Step2.lean — SCRATCH PROBE.  gLoop2Step/gUnloop2Step INSIDE their `requires`
   (`modulus < 2^cl`), against the CORRECTED `cliff*` defines. -/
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

def main : IO Unit := do
  for n in [4,5,6] do
    let r := costOf 45 "gLoop2Step" [n,3,5,0,0]
    IO.println s!"  gLoop2Step n={n} cl=3 md=5: {r}"
  for n in [4,5,6] do
    let r := costOf 45 "gUnloop2Step" [n,3,5,0,0]
    IO.println s!"  gUnloop2Step n={n} cl=3 md=5: {r}"
  for bp in [(3,5),(4,9),(5,21)] do
    let (b,p) := bp
    let r := costOf 45 "gidneyModAddBack" [b,p,0]
    IO.println s!"  gidneyModAddBack bits={b} p={p}: {r}"
