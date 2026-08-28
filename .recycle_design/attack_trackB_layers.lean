import FormalRV.Audit.CainXu2026.CainXuPPMProtocol
import FormalRV.Shor.Program.GE2021QCLA

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GidneyWeld (flatC)
open FormalRV.Shor.Program.GE2021Paper
open FormalRV.Shor.Program.GE2021QCLA
open FormalRV.Audit.CainXu2026.CainXuPPMProtocol

def envB : VarEnv := [("w",5),("wMul",3),("numWin",3)] ++ fullEnvG
def envC : VarEnv := [("w",3),("wMul",1),("numWin",9)] ++ fullEnvG

def instAt (e : VarEnv) : Circ := Circ.instantiate env arrs 60000 e ge2021FullShor
def instQCLAAt (e : VarEnv) : Circ :=
  Circ.instantiate (qclaEnv fullLg fullAncBase) arrs 60000 e ge2021FullShorQCLA

#eval do
  IO.println s!"flat A = {(flatC arrs fullEnvG (instAt fullEnvG)).length}"
  IO.println s!"flat B = {(flatC arrs envB (instAt envB)).length}"
  IO.println s!"flat C = {(flatC arrs envC (instAt envC)).length}"

-- DEAD-KEY CONTROL
#eval do
  let e1 := [("w",3)]   ++ fullEnvG
  let e2 := [("w",999)] ++ fullEnvG
  IO.println s!"DEAD-KEY @A(shipped): identical? {flatC arrs e1 (instAt e1) == flatC arrs e2 (instAt e2)}"
  let f1 := [("w",5),("wMul",3),("numWin",3)] ++ fullEnvG
  let f2 := [("w",999),("wMul",3),("numWin",3)] ++ fullEnvG
  IO.println s!"DEAD-KEY @B(proposed): identical? {flatC arrs f1 (instAt f1) == flatC arrs f2 (instAt f2)}"

#eval do
  let ws := toffLayerWidths 1160 (instQCLAAt envB)
  IO.println s!"B widths: len={ws.length} sum={ws.foldl (·+·) 0} max={ws.foldl max 0} lt5={(ws.filter (· < 5)).length} ge5={(ws.filter (· >= 5)).length} paperTimed={paperTimedLayers ws} naive={3*ws.length} avgx100={ws.foldl (·+·) 0 * 100 / ws.length} ratio={3*ws.length*100/(paperTimedLayers ws)}"

#eval do
  let lp := circuitToCainXuLProg 1160 1000000 2000000 (instQCLAAt envB)
  IO.println s!"B LProg: len={lp.length} timed={timedLayers lp} magic={magicRequests lp} wf={LProg.wf lp}"
