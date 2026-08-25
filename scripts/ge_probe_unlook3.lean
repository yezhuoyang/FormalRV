/-
  scripts/ge_probe_unlook3.lean — ⚠ PROBE.  Measures the CONCRETE costs the §19 anti-vacuity pins
  will assert, so they are readings and not guesses.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000

namespace GeProbeUnlook3

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

prog_env pG from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

def tbl : Nat → Nat := fun j => (7 * j + 3) % 8
def aE : ArrEnv := [("Tbar", tbl), ("T", tbl)]

/-- `ge2021Unlookup(W=3, posBase=20, posStride=1, segLen=3, segStride=3, w=2,
    addrBase=0, ppLow=2, ppHigh=4, tOff=0, cb=0)` -/
#eval (Circ.cost? [] aE (elabAt pG aE 40 []
  (Circ.call "ge2021Unlookup"
    [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0, .lit 0]
    MapExpr.idM))).map (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

/-- the same call at ZERO fuel — the `∃` control. -/
#eval (Circ.cost? [] aE (elabAt pG aE 0 []
  (Circ.call "ge2021Unlookup"
    [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0, .lit 0]
    MapExpr.idM))).isSome

/-- `powerProductRelease(k=3, addrBase=0, ppBase=10, cb=0)` -/
#eval (Circ.cost? [] aE (elabAt pG aE 30 []
  (Circ.call "powerProductRelease" [.lit 3, .lit 0, .lit 10, .lit 0] MapExpr.idM))).map
    (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

/-- `ge2021UnlookPhaseup(W=3, 20,1,3,3, kL=1, kH=1, ppLow=2, ppHigh=4, tOff=0, cb=0)` -/
#eval (Circ.cost? [] aE (elabAt pG aE 30 []
  (Circ.call "ge2021UnlookPhaseup"
    [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 1, .lit 1, .lit 2, .lit 4, .lit 0, .lit 0]
    MapExpr.idM))).map (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

/-- the ℕ-level prediction: `czUnlookN 3 1 1 0 tbl` and the row popcounts it sums. -/
#eval (List.range 3).map (fun i =>
  (List.range 2).map (fun mL => (List.range 2).map (fun mH =>
    if (tbl (0 * (3 * 2 ^ 1) + i * 2 ^ 1 + mL)).testBit mH then 1 else 0)))

/-- ★ a SECOND width, for the two-point fuel/width check: `w = 4, W = 5, tOff = 1`.
    `halfLo 4 = 2`, `halfHi 4 = 2`, `2^2 = 4`. -/
#eval (Circ.cost? [] aE (elabAt pG aE 60 []
  (Circ.call "ge2021Unlookup"
    [.lit 5, .lit 40, .lit 1, .lit 5, .lit 5, .lit 4, .lit 0, .lit 4, .lit 8, .lit 1, .lit 0]
    MapExpr.idM))).map (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

end GeProbeUnlook3
