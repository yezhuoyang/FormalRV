/-
  scripts/ProbeCxAxis2.lean — AXIS 2 probe: the lookup-addition chain's Clifford column.

  ⚠ SCRATCH.  Measures the CIRCUIT against the LINE at the two places where the CainXu lane's
  `define`s differ from the GE2021 lane's:
      GE2021 : cliffPPRelease(k) = 5*toffPP(k) + k + 1 ;  cliffUnlookup … + 3*czUnlookup
      CainXu : cliffPPRelease(k) = 3*toffPP(k) + k + 1 ;  cliffUnlookup … +   czUnlookup
  `CZ(a,b)` parses to `Circ.ctrl a (Circ.Rz b 0)` = `crzCost 0 = { cliff := 3 }` (FROZEN).
-/
import FormalRV.Audit.CainXu2026.Resource.Logical.Summary.ResourceProof

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.Audit.CainXu2026.ResourceProof

/-- a tiny env carrying only `dim`; every other name is passed as a literal. -/
def leafEnv : VarEnv := [("dim", 4096)]

def priceCall (aenv : ArrEnv) (fuel : Nat) (nm : String) (args : List GExpr) : Option Cost :=
  Circ.cost? leafEnv aenv (elabAt cxGadgets aenv fuel leafEnv (Circ.call nm args MapExpr.idM))

/-- ── (A) `powerProductRelease(k, addrBase, ppBase, cb)` : circuit ‖ `cliffPPReleaseN k`. -/
def probeRelease (k : Nat) : Nat × Option Nat × Nat :=
  (k, (priceCall [] 20 "powerProductRelease" [.lit k, .lit 0, .lit 64, .lit 0]).map (·.cliff),
      cliffPPReleaseN k)

#eval (List.range 5).map probeRelease

/-- ── (B) `cxUnlookup(W, posBase, posStride, segLen, segStride, w, addrBase, ppLow, ppHigh,
    tOff, cb)` : circuit ‖ `cliffUnlookupN`.  Run at a ZERO table and at a NONZERO one, because
    `czUnlookup` is invisible when `Tbar = 0`. -/
def probeUnlook (tbf : Nat → Nat) (ww w : Nat) : Nat × Nat × Option Nat × Nat :=
  (ww, w,
   (priceCall [("T", fun _ => 0), ("Tbar", tbf)] 24 "cxUnlookup"
      [.lit ww, .lit 200, .lit 1, .lit 4, .lit 5, .lit w, .lit 0,
       .lit 64, .lit 128, .lit 0, .lit 0]).map (·.cliff),
   cliffUnlookupN tbf ww w 0)

-- Tbar ≡ 0  (this is the table the whole-program divergence was measured at)
#eval [probeUnlook (fun _ => 0) 1 2, probeUnlook (fun _ => 0) 1 3,
       probeUnlook (fun _ => 0) 1 4, probeUnlook (fun _ => 0) 2 3]
-- Tbar ≡ 1 and ≡ 3  (nonzero ⇒ exercises `czUnlookup`)
#eval [probeUnlook (fun _ => 1) 1 3, probeUnlook (fun _ => 3) 1 3,
       probeUnlook (fun _ => 3) 2 4]

/-- ── (C) the whole-program sweep, `wMul` × `numMults`, all five keys. -/
def envAt (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
    recSlots : Nat) : VarEnv :=
  [ ("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("gSep", gSep)
  , ("pieceLen", pieceLen), ("lgPiece", lgPiece), ("wExp", wExp), ("wMul", wMul), ("W", W)
  , ("numMults", numMults), ("numWinMul", numWinMul), ("tSize", tSize), ("nA", nA)
  , ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", recSlots) ]

def compareAt (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
    recSlots : Nat) : Option Cost × Cost :=
  ( Circ.cost? (envAt bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul
                  tSize nA recSlots) []
      (elabAt cxGadgets [] 40
        (envAt bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
          recSlots) cxProgC)
  , cxTopCost (fun _ => 0) (fun _ => 0) bits cm nn ninv gSep pieceLen lgPiece wExp wMul W
      numMults numWinMul tSize nA )

/-- the sweep grid: `bits=4 cm=2 N=Ninv=9 gSep=4 pieceLen=4 lgPiece=2 wExp=1 W=1 tSize=2`,
    `numWinMul = ceilDiv(pieceCount(4,4)*4, wMul) = ceilDiv(4, wMul)`, `nA = 1` (axis 1 silent). -/
def sweepRow (wMul numMults : Nat) : Nat × Nat × (Option Cost × Cost) :=
  (wMul, numMults,
   compareAt 4 2 9 9 4 4 2 1 wMul 1 numMults ((4 + wMul - 1) / wMul) 2 1 512)

#eval sweepRow 1 1
#eval sweepRow 2 1
#eval sweepRow 3 1
#eval sweepRow 1 3
#eval sweepRow 2 3
#eval sweepRow 3 3

-- ── the admissible point itself (nA = 3, so axis 1 is LIVE here; watch `cliff` only)
#eval compareAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120

-- ── (C') `wMul = 3` needs more fuel (`w = 4`, a 2^4-address QROM).
def sweepRowF (fuel wMul numMults : Nat) : Nat × Nat × Option Cost × Cost :=
  (wMul, numMults,
   Circ.cost? (envAt 4 2 9 9 4 4 2 1 wMul 1 numMults ((4 + wMul - 1) / wMul) 2 1 512) []
     (elabAt cxGadgets [] fuel
       (envAt 4 2 9 9 4 4 2 1 wMul 1 numMults ((4 + wMul - 1) / wMul) 2 1 512) cxProgC),
   cxTopCost (fun _ => 0) (fun _ => 0) 4 2 9 9 4 4 2 1 wMul 1 numMults
     ((4 + wMul - 1) / wMul) 2 1)

#eval sweepRowF 60 3 1
#eval sweepRowF 60 3 3

-- ── (D) FUEL INVARIANCE: the circuit price must not move with fuel above the floor.
#eval (List.range 6).map (fun j =>
  (40 + j, (Circ.cost? (envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120) []
     (elabAt cxGadgets [] (40 + j) (envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120) cxProgC)).map (·.cliff)))
#eval (List.range 4).map (fun j =>
  (55 + j, (Circ.cost? (envAt 4 2 9 9 4 4 2 1 3 1 1 2 2 1 512) []
     (elabAt cxGadgets [] (55 + j) (envAt 4 2 9 9 4 4 2 1 3 1 1 2 2 1 512) cxProgC)).map (·.cliff)))

-- ── (E) LOOP-VARIABLE PERTURBATION: the price must be invariant under junk bindings for every
--    loop variable the bodies bind (`m p k i S u j g d a mL mH`).  If it is not, the elaboration
--    is reading a stale binding and the number is not trustworthy.
def junk : VarEnv :=
  [("m", 77), ("p", 77), ("k", 77), ("i", 77), ("S", 77), ("u", 77), ("j", 77), ("g", 77),
   ("d", 77), ("a", 77), ("mL", 77), ("mH", 77), ("e", 77), ("s", 77)]

#eval (Circ.cost? (junk ++ envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120) []
        (elabAt cxGadgets [] 44 (junk ++ envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120) cxProgC)).map (·.cliff)
#eval (Circ.cost? (envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120 ++ junk) []
        (elabAt cxGadgets [] 44 (envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120 ++ junk) cxProgC)).map (·.cliff)
