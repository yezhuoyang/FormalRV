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
  dumpRes "cuccaroMAJ" cxMAJReq
  dumpBody "cuccaroMAJ"
  dumpRes "cuccaroUMA" cxUMAReq
  dumpBody "cuccaroUMA"
  dumpRes "qclaFanout" cxFanoutReq
  dumpBody "qclaFanout"
  dumpRes "qclaFanoutInv" cxFanoutInvReq
  dumpBody "qclaFanoutInv"
  dumpRes "qclaCompute" cxComputeReq
  dumpRes "qclaComputeInv" cxComputeInvReq
  IO.println "── prices"
  priceIt "cuccaroMAJ" [.lit 1, .lit 2, .lit 3] 3
  priceIt "cuccaroMAJ" [.lit 1, .lit 2, .lit 3] 2
  priceIt "cuccaroUMA" [.lit 1, .lit 2, .lit 3] 2
  priceIt "qclaFanout" [.lit 5, .lit 0, .lit 1] 3
  priceIt "qclaFanoutInv" [.lit 5, .lit 0, .lit 1] 4
  IO.println "── fanout body after 3 peels"
  IO.println s!"{repr (elabAt cxGadgets [] 3 [] (Circ.call "qclaFanout" [.lit 5, .lit 0, .lit 1] MapExpr.idM))}"
