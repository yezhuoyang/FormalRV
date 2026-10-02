import FormalRV.Audit.CainXu2026.Resource.Logical.Summary.ResourceProof

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.Audit.CainXu2026.ResourceProof

/-- the program env at an arbitrary `(numMults, wMul, numWinMul, bits, cm, N, Ninv, gSep,
    pieceLen, lgPiece, nA)`, with the layout pushed far enough out to satisfy `cxLayout`. -/
def envAt (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
    recSlots : Nat) : VarEnv :=
  [ ("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("gSep", gSep)
  , ("pieceLen", pieceLen), ("lgPiece", lgPiece), ("wExp", wExp), ("wMul", wMul), ("W", W)
  , ("numMults", numMults), ("numWinMul", numWinMul), ("tSize", tSize), ("nA", nA)
  , ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", recSlots) ]

/-- circuit vector vs line vector, at one point. -/
def compareAt (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
    recSlots : Nat) : Option Cost × Cost :=
  ( Circ.cost? (envAt bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
                  tSize nA recSlots) []
      (elabAt cxGadgets [] 40
        (envAt bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
          recSlots) cxProgC)
  , cxTopCost (fun _ => 0) (fun _ => 0) bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
      numMults numWinMul tSize nA )

-- ── AXIS 1: `numMults` (1, 2, 3) at the §21h widths.  `nA = numMults*wExp`.
#eval compareAt 3 2 3 3 4 5 2 1 1 1 1 1 2 1 64
#eval compareAt 3 2 3 3 4 5 2 1 1 1 2 1 2 2 64
#eval compareAt 3 2 3 3 4 5 2 1 1 1 3 1 2 3 64

-- ── AXIS 2: `nA` (1, 2, 3) at `numMults = 3, wExp = 1` — the readout ladder's other input
#eval compareAt 3 2 3 3 4 5 2 1 1 1 3 1 2 1 64
#eval compareAt 3 2 3 3 4 5 2 1 1 1 3 1 2 2 64

-- ── AXIS 3: `wMul` (1, 2) at the §21h `numMults = 1`
#eval compareAt 4 2 9 9 4 4 2 1 1 1 1 2 2 1 64
#eval compareAt 4 2 9 9 4 4 2 1 2 1 1 2 2 1 64

-- ── the admissible point itself
#eval compareAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120

-- ── the readout sub-columns of the LINE, isolated
#eval ((List.range 4).map (fun nm => (nm, (List.range nm).foldl (fun a m => a + tIdealReadN 1 3 m) 0)),
       (List.range 4).map (fun nm => (nm, (List.range nm).foldl (fun a m => a + rotIdealReadN 1 3 m) 0)),
       (List.range 4).map (fun nm => (nm, (List.range nm).foldl (fun a m => a + cliffIdealReadN 1 3 m) 0)))
#eval ((List.range 3).map (fun m => (m, tIdealReadN 1 3 m, rotIdealReadN 1 3 m, cliffIdealReadN 1 3 m)))
#eval ((List.range 3).map (fun m => (m, tIdealReadN 1 1 m, rotIdealReadN 1 1 m, cliffIdealReadN 1 1 m)))
