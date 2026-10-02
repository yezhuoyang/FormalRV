import FormalRV.Audit.CainXu2026.Resource.Logical.Summary.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

namespace Refute

/-! ## A. THE ENVIRONMENTS ARE REAL, NOT EMPTY -/
#eval cxGadgets.length
#eval cxDefs.length
#eval cxDefs.map (fun d => d.1) |>.length
#eval (cxDefs.find? (fun s => s.1 == "cliffMulInPlace")).isSome
#eval (cxDefs.find? (fun s => s.1 == "cliffCosetPrep")).isSome
#eval (cxDefs.find? (fun s => s.1 == "toffRunwayQ")).isSome
#eval (cxDefs.find? (fun s => s.1 == "cliffRunwayQ")).isSome

/-! ## B. RE-MEASURE THE ELABORATED CIRCUIT COST — runway adders -/
-- expected from the .prog defines by hand: toff = 2*ipToff(5,2) = 40, t = 280, cliff = 2*23 = 46
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 30 []
    (Circ.call "qclaRunwayAdd" [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 30 []
    (Circ.call "qclaRunwayAddC" [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22] MapExpr.idM))

-- FUEL SWEEP: where does it actually start to price?  Report claims threshold 21.
#eval (List.range 26).map (fun f =>
  (f, (Circ.cost? [] [] (elabAt cxGadgets [] f []
        (Circ.call "qclaRunwayAdd" [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22]
          MapExpr.idM))).isSome))

/-! ## C. RE-MEASURE — mulInPlaceConst / cosetPrepFromZero -/
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 25 []
    (Circ.call "mulInPlaceConst" [.lit 3, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 25 []
    (Circ.call "cosetPrepFromZero"
      [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] MapExpr.idM))

-- A SECOND, NON-DEGENERATE WIDTH — does the pair still agree away from the shipped witness?
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 25 []
    (Circ.call "mulInPlaceConst" [.lit 5, .lit 7, .lit 23, .lit 0, .lit 8, .lit 16] MapExpr.idM))
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 30 []
    (Circ.call "cosetPrepFromZero"
      [.lit 5, .lit 3, .lit 7, .lit 23, .lit 4, .lit 0, .lit 8, .lit 16] MapExpr.idM))
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 30 []
    (Circ.call "qclaRunwayAdd" [.lit 12, .lit 4, .lit 7, .lit 2, .lit 0, .lit 45] MapExpr.idM))

/-! ## D. THE PROGRAM ROW — report says {t:=910, toff:=130, cliff:=349, rot:=0, meas:=20} @ 40 -/
open FormalRV.Audit.CainXu2026.ResourceProof in
#eval Circ.cost? cxProgEnv [] (elabAt cxGadgets [] 40 cxProgEnv cxProgC)
open FormalRV.Audit.CainXu2026.ResourceProof in
#eval Circ.cost? cxProgEnv [] (elabAt cxGadgets [] 30 cxProgEnv cxProgC)
open FormalRV.Audit.CainXu2026.ResourceProof in
#eval Circ.cost? cxProgEnv [] (elabAt cxGadgets [] 60 cxProgEnv cxProgC)

/-! ## E. IS THE `requires` REALLY SATISFIED AT THE SHIPPED WITNESSES? -/
-- mulInPlaceConst @ bits=3 cst=3 cstInv=3 regBase=0 accBase=4 addBase=8 dim=64
#eval (decide (0 < 3), decide (3 * 3 % 2 ^ 3 = 1), decide (3 < 2 ^ 3), decide (3 < 2 ^ 3), decide (0 + 3 ≤ 4), decide (4 + 3 ≤ 8), decide (8 + 3 + 1 ≤ 64))
-- cosetPrepFromZero @ bits=3 cm=2 N=3 Ninv=3 kOff=1
#eval (decide (0 < 2), decide (2 ≤ 3), decide (1 < 3), decide (3 % 2 = 1), decide (3 * 3 % 2 ^ 3 = 1), decide (3 < 2 ^ 3), decide (3 < 2 ^ 3), decide (0 + 3 ≤ 4), decide (4 + 3 ≤ 8), decide (8 + 3 + 1 ≤ 64))
-- qclaRunwayAdd @ bits=8 gSep=4 pieceLen=5 lg=2 qbase=0 ancBase=22 dim=64
--   regWidth(8,4,5) = pieceCount(8,4)*(2*5+1) = 2*11 = 22
#eval (decide (0 < 8), decide (0 < 4), decide (2 < 5), decide (2 ^ 2 ≤ 5), decide (5 < 2 * 2 ^ 2), (8 + 4 - 1) / 4 * (2 * 5 + 1), decide (0 + 22 ≤ 22), decide (22 + 22 ≤ 64))

end Refute
