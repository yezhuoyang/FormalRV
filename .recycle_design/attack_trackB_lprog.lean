import FormalRV.Audit.CainXu2026.CainXuPPMProtocol
import FormalRV.Shor.Program.GE2021QCLA

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021Paper
open FormalRV.Shor.Program.GE2021QCLA
open FormalRV.Audit.CainXu2026.CainXuPPMProtocol
open FormalRV.PPM.Prog

def envB : VarEnv := [("w",5),("wMul",3),("numWin",3)] ++ fullEnvG

def instQCLAB : Circ :=
  Circ.instantiate (qclaEnv fullLg fullAncBase) arrs 60000 envB ge2021FullShorQCLA

#eval do
  let lp := circuitToCainXuLProg 1160 1000000 2000000 instQCLAB
  IO.println s!"B LProg: len={lp.length} timed={timedLayers lp} magic={magicRequests lp} wf={LProg.wf lp}"
  let toff := (Circ.cost envB arrs instQCLAB).toff
  IO.println s!"B toff={toff}  magic==toff? {magicRequests lp == toff}  timed/3={timedLayers lp / 3}  avg={magicRequests lp * 100 / (timedLayers lp / 3)}"

-- rwPredicted cross-checks used by the re-aimed harnesses
#eval do
  IO.println s!"rwPredicted 1..5 (bits=6,gSep=3,pieceLen=4) = {(List.range 5).map (fun i => rwPredicted (i+1) 6 3 4)}"
