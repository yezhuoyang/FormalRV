/-
  scripts/ProbeCxCompute.lean — SCRATCH PROBE for the `qclaCompute` / `qclaComputeInv` packet.
  Delete when the columns are closed.  Measures, never asserts.
-/
import FormalRV.Audit.CainXu2026.Resource.Logical.Summary.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.Audit.CainXu2026.ResourceProof

def args : List GExpr :=
  [.lit 5, .lit 2, .lit 30, .lit 0, .lit 1, .lit 8, .lit 20]

def peel (g : String) (f : Nat) : IO Unit := do
  let c := Circ.cost? [] [] (elabAt cxGadgets [] f [] (Circ.call g args MapExpr.idM))
  IO.println s!"  {g} @ {f} peels : {repr c}"

def main : IO Unit := do
  IO.println "── COST AT EACH PEEL DEPTH (n=5, lg=2, qa=30, qb=0, st=1, qz=8, qx=20)"
  for f in [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] do
    peel "qclaCompute" f
  for f in [0,7,12,13,14] do
    peel "qclaComputeInv" f
  IO.println "── THE PARSED `requires` OF qclaCompute"
  IO.println s!"  binders  = {repr cxComputeReq.binders}"
  IO.println s!"  requires = {repr cxComputeReq.requires}"
  IO.println "── THE PARSED `requires` OF qclaComputeInv"
  IO.println s!"  binders  = {repr cxComputeInvReq.binders}"
  IO.println s!"  requires = {repr cxComputeInvReq.requires}"
  IO.println s!"  qWidth(compute) = {repr cxComputeReq.qWidth}"
