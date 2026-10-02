import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

/-- The ADMISSIBLE point found by `scripts/ProbeCxAdmissiblePoint.lean`:
    `bits=4, cm=2, N=Ninv=9, gSep=4, pieceLen=4, lgPiece=2, wExp=1, wMul=2, W=1,
     numMults=3, numWinMul=2, tSize=2, nA=3` with `ehM=3, ehL=0, ehD=6`, `recSlots=120`
    and a layout that satisfies `cxLayout` (`addrZone + numWinMul*zoneStride ≤ accBase`). -/
def envNew : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 2), ("W", 1), ("numMults", 3), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 3), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", 120) ]

-- ⚠ THE DECISIVE MEASUREMENT: does the whole program still PRICE at the admissible point?
#eval (Circ.hasCall (elabAt cxGadgets [] 40 envNew cxProgC))
#eval Circ.cost? envNew [] (elabAt cxGadgets [] 40 envNew cxProgC)
