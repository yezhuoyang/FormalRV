/-
  scripts/ge_probe_modexp2.lean — ⚠ PROBE.  The ZERO-TABLE reading of §23's Clifford column, so the
  `*_sees_the_table` control is a MEASUREMENT and not a guess.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000000

namespace GeProbeModExp2

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

prog_env pG from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

def aZero : ArrEnv := [("T", fun _ => 0), ("Tbar", fun _ => 0)]
def aReal : ArrEnv := [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]

def modExpCall : Circ :=
  Circ.call "gModExpIdealLoaded"
    [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
     .lit 53, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM

#eval (Circ.cost? [] aReal (elabAt pG aReal 100 [] modExpCall)).map
  (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))
#eval (Circ.cost? [] aZero (elabAt pG aZero 100 [] modExpCall)).map
  (fun c => (c.t, c.toff, c.cliff, c.rot, c.meas))

end GeProbeModExp2
