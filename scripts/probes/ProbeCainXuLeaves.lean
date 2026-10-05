import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

def dumpRes (nm : String) (r : SpecBlock) : IO Unit := do
  IO.println s!"── {nm}.resource = {repr r.resource}"

def dumpBody (nm : String) : IO Unit :=
  match GadgetEnv.find cxGadgets nm with
  | none => IO.println s!"── {nm}: NOT FOUND"
  | some d => IO.println s!"── {nm} params={d.params}\n     body={repr d.body}"

def priceIt (nm : String) (args : List GExpr) (f : Nat) : IO Unit :=
  IO.println s!"   {nm} @fuel {f} = {repr (Circ.cost? [] [] (elabAt cxGadgets [] f [] (Circ.call nm args MapExpr.idM)))}"

def main : IO Unit := do
  for nm in ["relocAdder", "relocMajChain", "relocUmaChainRev", "cPrepMasked", "cPrepConst",
             "cxExpMeasure", "qclaFanoutInv"] do
    dumpBody nm
  dumpRes "relocAdder" cxRelocAdderReq
  dumpRes "cPrepMasked" cxPrepMaskedReq
  dumpRes "cPrepConst" cxPrepConstReq
  dumpRes "cxExpMeasure" cxExpMeasureReq
  dumpRes "qclaFanoutInv" cxFanoutInvReq
  IO.println "── prices (sweep fuel)"
  for f in [3,4,5,6,7,8] do
    priceIt "relocAdder" [.lit 5, .lit 0, .lit 8] f
  for f in [2,3,4] do
    priceIt "cPrepMasked" [.lit 0, .lit 8, .lit 13, .lit 5] f
    priceIt "cPrepConst" [.lit 8, .lit 13, .lit 5] f
    priceIt "cxExpMeasure" [.lit 2, .lit 0, .lit 8, .lit 3, .lit 0] f
    priceIt "qclaFanoutInv" [.lit 5, .lit 0, .lit 1] f
