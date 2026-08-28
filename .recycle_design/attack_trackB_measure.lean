import FormalRV.Audit.CainXu2026.CainXuPPMProtocol
import FormalRV.Shor.Program.GE2021QCLA

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021Paper
open FormalRV.Shor.Program.GE2021QCLA
open FormalRV.Audit.CainXu2026.CainXuPPMProtocol

/-- The PROPOSED corrected environment: prepend the overrides (GExpr.eval takes the FIRST match). -/
def envB : VarEnv := [("w",5),("wMul",3),("numWin",3)] ++ fullEnvG

/-- Control C: wMul=1, numWin=9 (the rejected alternative). -/
def envC : VarEnv := [("w",3),("wMul",1),("numWin",9)] ++ fullEnvG

/-- Control: half-fix, wMul=3 but numWin still 2. -/
def envHalf : VarEnv := [("w",5),("wMul",3),("numWin",2)] ++ fullEnvG

def instAt (e : VarEnv) : Circ :=
  Circ.instantiate env arrs 60000 e ge2021FullShor

def instQCLAAt (e : VarEnv) : Circ :=
  Circ.instantiate (qclaEnv fullLg fullAncBase) arrs 60000 e ge2021FullShorQCLA

def report (tag : String) (e : VarEnv) : IO Unit := do
  let i := instAt e
  let q := instQCLAAt e
  let ci := Circ.cost e arrs i
  let cq := Circ.cost e arrs q
  let wi := Circ.wireBound e arrs i
  let wq := Circ.wireBound e arrs q
  IO.println s!"{tag}: RIPPLE toff={ci.toff} cliff={ci.cliff} wire={wi} hasCall={i.hasCall} classicalOK={i.classicalOK} wtw={i.wellTypedWithin wi e arrs}"
  IO.println s!"{tag}: QCLA   toff={cq.toff} cliff={cq.cliff} wire={wq} hasCall={q.hasCall}"

#eval report "A shipped fullEnvG" fullEnvG
#eval report "B proposed         " envB
#eval report "C alt wMul=1 nW=9  " envC

-- ── flattened instruction counts ────────────────────────────────────────────
#eval do
  let l := flatC arrs fullEnvG (instAt fullEnvG)
  IO.println s!"flat A = {l.length}"
#eval do
  let l := flatC arrs envB (instAt envB)
  IO.println s!"flat B = {l.length}"
#eval do
  let l := flatC arrs envC (instAt envC)
  IO.println s!"flat C = {l.length}"

-- ── DEAD-KEY CONTROL: is `w` really dead in the shipped program? ────────────
#eval do
  let e1 := [("w",3)]   ++ fullEnvG
  let e2 := [("w",999)] ++ fullEnvG
  let l1 := flatC arrs e1 (instAt e1)
  let l2 := flatC arrs e2 (instAt e2)
  IO.println s!"DEAD-KEY @A: w=3 vs w=999 identical? {l1 == l2} (len {l1.length}/{l2.length})"
  let f1 := [("w",5),("wMul",3),("numWin",3)] ++ fullEnvG
  let f2 := [("w",999),("wMul",3),("numWin",3)] ++ fullEnvG
  let m1 := flatC arrs f1 (instAt f1)
  let m2 := flatC arrs f2 (instAt f2)
  IO.println s!"DEAD-KEY @B: w=5 vs w=999 identical? {m1 == m2} (len {m1.length}/{m2.length})"

-- ── CainXu layer measurements at A and B ────────────────────────────────────
def widthsAt (e : VarEnv) : List Nat := toffLayerWidths 1160 (instQCLAAt e)

#eval do
  let ws := widthsAt fullEnvG
  IO.println s!"A widths: len={ws.length} sum={ws.foldl (·+·) 0} max={ws.foldl max 0} lt5={(ws.filter (· < 5)).length} ge5={(ws.filter (· >= 5)).length} paperTimed={paperTimedLayers ws} naive={3*ws.length} avg={ws.foldl (·+·) 0 * 100 / ws.length}"

#eval do
  let ws := widthsAt envB
  IO.println s!"B widths: len={ws.length} sum={ws.foldl (·+·) 0} max={ws.foldl max 0} lt5={(ws.filter (· < 5)).length} ge5={(ws.filter (· >= 5)).length} paperTimed={paperTimedLayers ws} naive={3*ws.length} avg={ws.foldl (·+·) 0 * 100 / ws.length}"

#eval do
  let lp := circuitToCainXuLProg 1160 1000000 2000000 (instQCLAAt fullEnvG)
  IO.println s!"A LProg: len={lp.length} timed={timedLayers lp} magic={magicRequests lp} wf={LProg.wf lp}"

#eval do
  let lp := circuitToCainXuLProg 1160 1000000 2000000 (instQCLAAt envB)
  IO.println s!"B LProg: len={lp.length} timed={timedLayers lp} magic={magicRequests lp} wf={LProg.wf lp}"
