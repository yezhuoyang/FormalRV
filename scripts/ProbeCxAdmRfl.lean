import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

def cxProgEnvAdm : VarEnv :=
  [ ("bits", 4), ("cm", 2), ("N", 9), ("Ninv", 9), ("gSep", 4), ("pieceLen", 4)
  , ("lgPiece", 2), ("wExp", 1), ("wMul", 2), ("W", 1), ("numMults", 3), ("numWinMul", 2)
  , ("tSize", 2), ("nA", 3), ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", 120) ]

set_option maxHeartbeats 40000000 in
theorem probe_prices_at_the_admissible_point :
    Circ.cost? cxProgEnvAdm [] (elabAt cxGadgets [] 40 cxProgEnvAdm cxProgC)
      = some { t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120 } := rfl

set_option maxHeartbeats 40000000 in
theorem probe_refuses_at_thirty :
    Circ.cost? cxProgEnvAdm [] (elabAt cxGadgets [] 30 cxProgEnvAdm cxProgC) = none := rfl

#print axioms probe_prices_at_the_admissible_point
