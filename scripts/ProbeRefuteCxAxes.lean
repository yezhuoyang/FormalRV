/-
  scripts/ProbeRefuteCxAxes.lean — INDEPENDENT re-measurement of the two CainXu divergence axes.

  ⚠ SCRATCH / REFUTATION probe.  Deliberately imports ONLY `ProgramProof` (the fresh parse) and
  NOT `ResourceProof` — the Lean mirrors `cliffPPReleaseN` / `tIdealReadN` are STALE, so a probe
  that compares against them measures the mirror, not the line.  Every "line" number this probe is
  checked against is computed OUTSIDE Lean from the `.prog` text.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof

def leafEnv : VarEnv := [("dim", 4096)]

def priceCall (aenv : ArrEnv) (fuel : Nat) (nm : String) (args : List GExpr) : Option Cost :=
  Circ.cost? leafEnv aenv (elabAt cxGadgets aenv fuel leafEnv (Circ.call nm args MapExpr.idM))

/-! ── (A) AXIS 2 leaf: `powerProductRelease`, `cliff` at k = 0..5, at two fuels -/
#eval (List.range 6).map (fun k =>
  (k, (priceCall [] 20 "powerProductRelease" [.lit k, .lit 0, .lit 64, .lit 0]).map (·.cliff),
      (priceCall [] 30 "powerProductRelease" [.lit k, .lit 0, .lit 64, .lit 0]).map (·.cliff)))

/-! ── (B) AXIS 2 leaf: `cxUnlookup` cliff, at Tbar ≡ 0 / 1 / 3 -/
def unlook (tb : Nat) (ww w : Nat) : Option Nat :=
  (priceCall [("T", fun _ => 0), ("Tbar", fun _ => tb)] 24 "cxUnlookup"
     [.lit ww, .lit 200, .lit 1, .lit 4, .lit 5, .lit w, .lit 0,
      .lit 64, .lit 128, .lit 0, .lit 0]).map (·.cliff)

#eval [(1,3,0, unlook 0 1 3), (1,3,1, unlook 1 1 3), (1,3,3, unlook 3 1 3),
       (2,4,3, unlook 3 2 4), (1,2,0, unlook 0 1 2), (2,3,0, unlook 0 2 3)]

/-! ── (C) AXIS 1 leaf: `cxIQFTRead` per m, and `cxIQFT` whole, at fuels 20 and 32 -/
def readAt (we m nA fuel : Nat) : Option (Nat × Nat × Nat) :=
  (priceCall [] fuel "cxIQFTRead" [.lit we, .lit 0, .lit m, .lit nA]).map
    (fun c => (c.t, c.rot, c.cliff))

#eval [1,2].flatMap (fun we => [1,2,3,4].flatMap (fun nA =>
        [0,1,2].map (fun m => (we, nA, m, readAt we m nA 20, readAt we m nA 32))))

def iqftAt (we nm nA fuel : Nat) : Option (Nat × Nat × Nat) :=
  (priceCall [] fuel "cxIQFT" [.lit we, .lit 0, .lit nm, .lit nA]).map
    (fun c => (c.t, c.rot, c.cliff))

#eval [1,2].flatMap (fun we => [1,2,3,4].map (fun nA =>
        (we, nA, iqftAt we 3 nA 24, iqftAt we 3 nA 40)))

/-! ── (D) THE WHOLE PROGRAM at the admissible point, and the wMul sweep at nA = 1. -/
def envAt (bits cm nn ninv gSep pieceLen lgPiece wExp wMul W numMults numWinMul tSize nA
    recSlots : Nat) : VarEnv :=
  [ ("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("gSep", gSep)
  , ("pieceLen", pieceLen), ("lgPiece", lgPiece), ("wExp", wExp), ("wMul", wMul), ("W", W)
  , ("numMults", numMults), ("numWinMul", numWinMul), ("tSize", tSize), ("nA", nA)
  , ("pBase", 0), ("wBase", 22), ("accBase", 300), ("addBase", 310)
  , ("ancZone", 44), ("addrZone", 200), ("expWire", 320), ("recBase", 330), ("ctrlWire", 340)
  , ("dim", 4096), ("recSlots", recSlots) ]

def progCost (aenv : ArrEnv) (fuel : Nat) (e : VarEnv) : Option Cost :=
  Circ.cost? e aenv (elabAt cxGadgets aenv fuel e cxProgC)

-- the admissible point, Tbar ≡ 0, three fuels
#eval [40,44,48].map (fun f => (f, progCost [] f (envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120)))
-- the admissible point with a NONZERO Tbar (exercises the `3*czUnlookup` half)
#eval [(1, progCost [("T", fun _ => 0), ("Tbar", fun _ => 1)] 44
          (envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120)),
       (3, progCost [("T", fun _ => 0), ("Tbar", fun _ => 3)] 44
          (envAt 4 2 9 9 4 4 2 1 2 1 3 2 2 3 120))]
-- wMul sweep at nA = 1 (AXIS 1 silent), numMults = 1 then 3
#eval [1,2,3].flatMap (fun wm => [1,3].map (fun nm =>
        (wm, nm, (progCost [] 62 (envAt 4 2 9 9 4 4 2 1 wm 1 nm ((4 + wm - 1) / wm) 2 1 512)))))
