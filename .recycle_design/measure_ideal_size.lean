import FormalRV.Shor.Program.GE2021IdealQFT
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (arrs)
open FormalRV.Shor.Program.GE2021IdealQFT
open FormalRV.Shor.Program.GidneyWeld (flatC)

def envB : VarEnv :=
  [ ("w",3), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)
  , ("pBase",0), ("wBase",20), ("addrZone",40)
  , ("qStart",0), ("numWin",3), ("tSize",32)
  , ("cb",0), ("ctrl",900), ("cm",2), ("N",15), ("Ninv",47), ("kOff",7)
  , ("regBase",300), ("accBase",320), ("addBase",340)
  , ("expWire",400), ("recBase",500), ("numMults",3), ("nExp",6), ("nA",4) ]

def rpt (nm : String) (e : VarEnv) : String :=
  let c := Circ.instantiate idealEnv arrs 60000 e ge2021IdealQFTFullShor
  let l := flatC arrs e c
  s!"{nm}: instrs={l.length} toff={(Circ.cost e arrs c).toff} wireBound={Circ.wireBound e arrs c} hasCall={c.hasCall} classicalOK={c.classicalOK}"

#eval rpt "ideal @ fullEnvG (wMul=1,numWin=2)" idealEnvG
#eval rpt "ideal @ envB     (wMul=3,numWin=3)" envB
