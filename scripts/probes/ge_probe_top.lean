/-
  scripts/probes/ge_probe_top.lean — ⚠ PROBE for §24, the WHOLE-PROGRAM column `ge2021Ideal`.

  Three questions, all MEASURED:
  1. does `prog_def` reach `ge2021Ideal`'s body at all (CainXu's `PPMTransport.lean` claims
     GE2021 "does not come through `parseChecked`" — `prog_env` already refutes that, but the
     `Circ` itself has to be seen);
  2. what is the FUEL FLOOR, fitted as `last-bad + 1` at TWO widths (fuel is NOT an up-set);
  3. what does the circuit cost at the admissible point, so §24 welds at a measured number.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000000

namespace GeProbeTop

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

prog_env pG from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
prog_def pC from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"

def aE : ArrEnv := [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]

/-- THE ADMISSIBLE POINT.  `regWidth(4,2,2) = 10`, `zoneStride(2,2) = 16`, `numWinMul = 2`. -/
def envA : VarEnv :=
  [("dim", 4096), ("bits", 4), ("cm", 1), ("N", 15), ("Ninv", 15),
   ("pBase", 0), ("wBase", 10), ("accBase", 52), ("addBase", 56),
   ("wExp", 2), ("wMul", 2), ("W", 2), ("w", 4), ("gSep", 2), ("pieceLen", 2),
   ("addrZone", 20), ("expWire", 61), ("recBase", 65),
   ("numMults", 2), ("numWin", 2), ("numWinMul", 2), ("tSize", 4),
   ("ctrl", 69), ("cb", 0), ("nA", 4), ("ehM", 4), ("ehL", 0), ("ehD", 8)]

/-- A SECOND admissible point, one multiplication wider — the fuel floor must be fitted twice. -/
def envB : VarEnv :=
  [("dim", 4096), ("bits", 4), ("cm", 1), ("N", 15), ("Ninv", 15),
   ("pBase", 0), ("wBase", 10), ("accBase", 52), ("addBase", 56),
   ("wExp", 2), ("wMul", 2), ("W", 2), ("w", 4), ("gSep", 2), ("pieceLen", 2),
   ("addrZone", 20), ("expWire", 61), ("recBase", 69),
   ("numMults", 3), ("numWin", 2), ("numWinMul", 2), ("tSize", 4),
   ("ctrl", 75), ("cb", 0), ("nA", 6), ("ehM", 6), ("ehL", 0), ("ehD", 8)]

def price (e : VarEnv) (F : Nat) : Option (Nat × Nat × Nat × Nat × Nat) :=
  (Circ.cost? e aE (elabAt pG aE F e pC)).map (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

-- 1. the program IS reachable
#eval Circ.hasCall pC

-- 2. the fuel ladder at BOTH points, 40..64
#eval ((List.range 25).map (· + 40)).map (fun i => (i, (price envA i).isSome))
#eval ((List.range 25).map (· + 40)).map (fun i => (i, (price envB i).isSome))

-- 3. the costs, and whether they are STABLE past the floor
#eval price envA 50
#eval price envA 55
#eval price envA 60
#eval price envA 70
#eval price envA 96
#eval price envB 60
#eval price envB 70
#eval price envB 96

-- 4. groundness AND free-variable cleanliness of the elaborate (rule 1)
#eval (Circ.hasCall (elabAt pG aE 60 envA pC), (elabAt pG aE 60 envA pC).freeVars [])

end GeProbeTop
