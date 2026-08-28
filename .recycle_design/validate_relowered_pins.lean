/- Assert the EXACT constants proposed for the re-lowered guards. Every one must print true. -/
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Shor.Program.GE2021QCLA
import FormalRV.Audit.CainXu2026.CainXuPPMProtocol

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021Paper
open FormalRV.Audit.CainXu2026.CainXuPPMProtocol
open FormalRV.PPM.Prog

def envB : VarEnv :=
  [ ("w",5), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)
  , ("pBase",0), ("wBase",20), ("addrZone",40)
  , ("qStart",0), ("numWin",3), ("tSize",32)
  , ("cb",0), ("ctrl",900), ("cm",2), ("N",15), ("Ninv",47), ("kOff",7)
  , ("regBase",300), ("accBase",320), ("addBase",340)
  , ("expWire",400), ("recBase",500), ("numMults",3), ("nExp",6), ("nA",4) ]

def instRipple : Circ := Circ.instantiate env arrs 60000 envB ge2021FullShor
def instQ : Circ :=
  Circ.instantiate (FormalRV.Shor.Program.GE2021QCLA.qclaEnv
    FormalRV.Shor.Program.GE2021QCLA.fullLg FormalRV.Shor.Program.GE2021QCLA.fullAncBase)
    arrs 60000 envB FormalRV.Shor.Program.GE2021QCLA.ge2021FullShorQCLA

-- GE2021QCLA §4, re-lowered
#eval
  let cOld := Circ.cost envB arrs instRipple
  let cNew := Circ.cost envB arrs instQ
  let wOld := Circ.wireBound envB arrs instRipple
  let wNew := Circ.wireBound envB arrs instQ
  (cOld.toff == 1248 && cNew.toff == 1680
    && cOld.cliff == 8161 && cNew.cliff == 8449
    && wOld == 901 && wNew == 917
    && cNew.toff - cOld.toff == 18 * (40 - 16)
    && wNew - wOld == 16
    && 18 * 16 * 100 / cOld.toff == 23
    && 18 * 40 * 100 / cNew.toff == 42)

-- CainXuPPMProtocol §4 / CainXuAllLayerGaps §2, re-lowered
#eval
  let ws := toffLayerWidths 1160 instQ
  let lp := circuitToCainXuLProg 1160 1000000 2000000 instQ
  let toff := (Circ.cost envB arrs instQ).toff
  (ws.length == 1248
    && (ws.filter (· < 5)).length == 1212 && (ws.filter (· ≥ 5)).length == 36
    && ws.foldl max 0 == 6
    && paperTimedLayers ws == 1320
    && 3 * ws.length == 3744
    && 3744 * 100 / 1320 == 283
    && LProg.wf lp
    && lp.length == 29146 && timedLayers lp == 3744
    && magicRequests lp == toff && toff == 1680
    && timedLayers lp / 3 == 1248
    && magicRequests lp * 100 / (timedLayers lp / 3) == 134
    && ws.foldl (·+·) 0 == 1680)
