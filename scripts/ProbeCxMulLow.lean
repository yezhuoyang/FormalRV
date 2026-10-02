import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

def probeEnv : VarEnv :=
  [ ("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("gSep", 4), ("pieceLen", 5)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 1), ("W", 1), ("numMults", 1), ("numWinMul", 1)
  , ("tSize", 2), ("nA", 1), ("pBase", 0), ("wBase", 22), ("accBase", 100), ("addBase", 110)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 300), ("recBase", 310), ("ctrlWire", 320)
  , ("dim", 4096), ("recSlots", 64) ]

-- the two new gadgets exist
#eval (GadgetEnv.find cxGadgets "mulAccConstLow").isSome
#eval (GadgetEnv.find cxGadgets "mulFromLowConst").isSome

-- mulAccConstLow at (bits=3, low=2, cst=3, src=0, acc=4, add=8)
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 30 []
    (Circ.call "mulAccConstLow"
      [.lit 3, .lit 2, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))

-- mulFromLowConst at (bits=3, low=2, cst=3, cstInv=3, reg=0, acc=4, add=8)
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 17 []
    (Circ.call "mulFromLowConst"
      [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 30 []
    (Circ.call "mulFromLowConst"
      [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))

-- and the un-elaborated call must refuse
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 0 []
    (Circ.call "mulFromLowConst"
      [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))

-- cosetPrepFromZero at (bits=3, cm=2, N=3, Ninv=3, kOff=1, 0, 4, 8)
#eval Circ.cost? [] []
  (elabAt cxGadgets [] 20 []
    (Circ.call "cosetPrepFromZero"
      [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] MapExpr.idM))

-- the whole program
#eval Circ.cost? probeEnv [] (elabAt cxGadgets [] 40 probeEnv cxProgC)
#eval Circ.cost? probeEnv [] (elabAt cxGadgets [] 30 probeEnv cxProgC)

-- the gadget count and the two lookups
#eval cxGadgets.length
#eval (cxDefs.find? (fun p => p.1 == "toffCosetPrep")).isSome
