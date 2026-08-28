import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Shor.Program.GE2021QCLA

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021Paper
open FormalRV.Shor.Program.GidneyWeld (flatC)
open GExpr Circ

private def v (s : String) : GExpr := var s

/-- paper coverage width: n + gpad + pieceCount, gpad = pieceLen - gSep, pieceCount = ceil(bits/gSep) -/
def mulInBitsOf (bits gSep pieceLen : Nat) : Nat :=
  bits + (pieceLen - gSep) + ((bits + gSep - 1) / gSep)

#eval (mulInBitsOf 2048 1024 1060, mulInBitsOf 6 3 4, mulInBitsOf 63 3 4, mulInBitsOf 9 3 4)

def envA : VarEnv := fullEnvG   -- baseline, wMul=1, numWin=2

def envB : VarEnv :=            -- wMul=3, numWin=3  (3*3 = 9 = mulInBits 6 3 4)
  [ ("w",3), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)
  , ("pBase",0), ("wBase",20), ("addrZone",40)
  , ("qStart",0), ("numWin",3), ("tSize",32)
  , ("cb",0), ("ctrl",900), ("cm",2), ("N",15), ("Ninv",47), ("kOff",7)
  , ("regBase",300), ("accBase",320), ("addBase",340)
  , ("expWire",400), ("recBase",500), ("numMults",3), ("nExp",6), ("nA",4) ]

def envC : VarEnv :=            -- wMul=1, numWin=9
  [ ("w",1), ("wExp",2), ("wMul",1), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)
  , ("pBase",0), ("wBase",20), ("addrZone",40)
  , ("qStart",0), ("numWin",9), ("tSize",32)
  , ("cb",0), ("ctrl",900), ("cm",2), ("N",15), ("Ninv",47), ("kOff",7)
  , ("regBase",300), ("accBase",320), ("addBase",340)
  , ("expWire",400), ("recBase",500), ("numMults",3), ("nExp",6), ("nA",4) ]

def instAt (e : VarEnv) : Circ := Circ.instantiate env arrs 60000 e ge2021FullShor

def report (nm : String) (e : VarEnv) : String :=
  let c := instAt e
  let cost := Circ.cost e arrs c
  let l := flatC arrs e c
  let wb := Circ.wireBound e arrs c
  let addrStride :=
    let ww := (e.find? (fun p => p.1 == "wExp")).elim 0 (·.2) + (e.find? (fun p => p.1 == "wMul")).elim 0 (·.2)
    2*ww + 2^(ww/2) + 2^(ww - ww/2)
  s!"{nm}: instrs={l.length} toff={cost.toff} cliff={cost.cliff} wireBound={wb} hasCall={c.hasCall} addrStride={addrStride}"

#eval report "A  fullEnvG (wMul=1,numWin=2)" envA
#eval report "B  wMul=3,numWin=3" envB
#eval report "C  wMul=1,numWin=9" envC
