/-
  scripts/ge_probe_larunway.lean — ⚠ PROBE.  Concrete costs for §20's anti-vacuity pins.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000000

namespace GeProbeLaRunway

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

prog_env pG from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

def tT : Nat → Nat := fun j => (7 * j + 3) % 8
def tB : Nat → Nat := fun j => (5 * j + 1) % 8
def aE : ArrEnv := [("T", tT), ("Tbar", tB)]

-- gLaRunwayAt(w=2, W=3, bits=4, gSep=2, pieceLen=2, addrBase=10, ancBase=12,
--             ppLow=14, ppHigh=16, runBase=0, ctrl=18, tOff=0, cb=0)
#eval (Circ.cost? [] aE (elabAt pG aE 60 []
  (Circ.call "gLaRunwayAt"
    [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
     .lit 18, .lit 0, .lit 0] MapExpr.idM))).map (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

#eval (Circ.cost? [] aE (elabAt pG aE 0 []
  (Circ.call "gLaRunwayAt"
    [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
     .lit 18, .lit 0, .lit 0] MapExpr.idM))).isSome

end GeProbeLaRunway
