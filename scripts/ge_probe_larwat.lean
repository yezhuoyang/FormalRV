/-
  scripts/ge_probe_larwat.lean — ⚠ PROBE.  Concrete costs for §21/§22/§23's anti-vacuity pins.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000000

namespace GeProbeLaRwAt

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

prog_env pG from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

def tT : Nat → Nat := fun j => (7 * j + 3) % 8
def tB : Nat → Nat := fun j => (5 * j + 1) % 8
def aE : ArrEnv := [("T", tT), ("Tbar", tB)]

-- gLaRwAtLoaded(wExp=1, wMul=1, W=3, bits=4, gSep=2, pieceLen=2, srcBase=0, tgtBase=10,
--               addrZone=20, eBase=28, eWin=0, m=0, k=0, ctrl=29, tOff=0, cb=0)
#eval (Circ.cost? [] aE (elabAt pG aE 80 []
  (Circ.call "gLaRwAtLoaded"
    [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 28,
     .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))).map
      (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

-- gMultiplyAddRwLoaded(wExp=1, wMul=1, W=3, bits=4, gSep=2, pieceLen=2, pBase=0, wBase=10,
--   addrZone=20, eBase=36, eWin=0, m=0, pass=0, numWin=1, numWinMul=1, tSize=8, ctrl=37, cb=0)
#eval (Circ.cost? [] aE (elabAt pG aE 90 []
  (Circ.call "gMultiplyAddRwLoaded"
    [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 36,
     .lit 0, .lit 0, .lit 0, .lit 1, .lit 1, .lit 8, .lit 37, .lit 0] MapExpr.idM))).map
      (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

-- gModExpIdealLoaded(wExp=1, wMul=1, W=3, bits=4, gSep=2, pieceLen=2, pBase=0, wBase=10,
--   addrZone=20, expWire=36, recBase=38, numMults=1, numWin=1, numWinMul=1, tSize=8,
--   ctrl=39, cb=0, nA=1)
#eval (Circ.cost? [] aE (elabAt pG aE 100 []
  (Circ.call "gModExpIdealLoaded"
    [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 36,
     .lit 38, .lit 1, .lit 1, .lit 1, .lit 8, .lit 39, .lit 0, .lit 1] MapExpr.idM))).map
      (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

end GeProbeLaRwAt
