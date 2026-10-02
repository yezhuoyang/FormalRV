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

def dumpDef (nm : String) : IO Unit :=
  match cxDefs.find? (fun p => p.1 == nm) with
  | none => IO.println s!"── define {nm}: NOT FOUND"
  | some d => IO.println s!"── define {nm} params={d.2.params}\n     body={repr d.2.body}"

def priceIt (nm : String) (args : List GExpr) (f : Nat) : IO Unit :=
  IO.println s!"   {nm} @fuel {f} = {repr (Circ.cost? [] [] (elabAt cxGadgets [] f [] (Circ.call nm args MapExpr.idM)))}"

def main : IO Unit := do
  dumpRes "mulInPlaceConst" cxMulInPlaceConstReq
  dumpRes "cosetPrepFromZero" cxCosetPrepReq
  IO.println "──────── bodies"
  dumpBody "ctrlAddConst"
  dumpBody "addConstInto"
  dumpBody "mulAccConst"
  dumpBody "cxCascade"
  dumpBody "accYSwapG"
  dumpBody "mulInPlaceConst"
  dumpBody "cosetPrepFromZero"
  dumpBody "hadamards"
  IO.println "──────── defines"
  dumpDef "toffRelocAdder"
  dumpDef "cliffRelocAdder"
  dumpDef "toffMulAccConst"
  dumpDef "toffMulInPlace"
  dumpDef "toffCosetPrep"
  dumpDef "cliffCtrlAddConst"
  dumpDef "cliffMulAccConst"
  dumpDef "cliffMulInPlace"
  dumpDef "cliffAddConstInto"
  dumpDef "cliffCosetPrep"
  dumpDef "popCount"
  IO.println "──────── prices  (bits=3, cst=3, cstInv=3 since 3*3=9=1 mod 8)"
  -- ctrlAddConst(bits, cst, ctrlIdx, accBase, addBase)
  priceIt "ctrlAddConst" [.lit 3, .lit 5, .lit 0, .lit 1, .lit 8] 8
  priceIt "ctrlAddConst" [.lit 3, .lit 5, .lit 0, .lit 1, .lit 8] 12
  priceIt "ctrlAddConst" [.lit 3, .lit 5, .lit 0, .lit 1, .lit 8] 16
  -- addConstInto(bits, cst, accBase, addBase)
  priceIt "addConstInto" [.lit 3, .lit 5, .lit 1, .lit 8] 12
  -- cxCascade(n, cStride, cBase, tStride, tBase)
  priceIt "cxCascade" [.lit 3, .lit 1, .lit 0, .lit 1, .lit 8] 3
  priceIt "cxCascade" [.lit 3, .lit 1, .lit 0, .lit 1, .lit 8] 4
  -- accYSwapG(bits, aBase, aStride, yBase, yStride)
  priceIt "accYSwapG" [.lit 3, .lit 0, .lit 1, .lit 8, .lit 1] 6
  priceIt "accYSwapG" [.lit 3, .lit 0, .lit 1, .lit 8, .lit 1] 8
  -- mulAccConst(bits, cst, srcBase, accBase, addBase)
  priceIt "mulAccConst" [.lit 3, .lit 3, .lit 0, .lit 4, .lit 8] 14
  priceIt "mulAccConst" [.lit 3, .lit 3, .lit 0, .lit 4, .lit 8] 16
  priceIt "mulAccConst" [.lit 3, .lit 3, .lit 0, .lit 4, .lit 8] 18
  -- mulInPlaceConst(bits, cst, cstInv, regBase, accBase, addBase)
  priceIt "mulInPlaceConst" [.lit 3, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] 18
  priceIt "mulInPlaceConst" [.lit 3, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] 20
  -- cosetPrepFromZero(bits, cm, N, Ninv, kOff, regBase, accBase, addBase)
  priceIt "cosetPrepFromZero" [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] 20
  priceIt "cosetPrepFromZero" [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] 22
  priceIt "hadamards" [.lit 0, .lit 2] 3
