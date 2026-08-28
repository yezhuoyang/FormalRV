import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Preservation
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021.Fold.Preservation
open FormalRV.Shor.ProgramAdapters.GE2021RunwayChainBodies

def envB5 : VarEnv :=
  [ ("w",5), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)
  , ("pBase",0), ("wBase",20), ("addrZone",40)
  , ("qStart",0), ("numWin",3), ("tSize",32)
  , ("cb",0), ("ctrl",900), ("cm",2), ("N",15), ("Ninv",47), ("kOff",7)
  , ("regBase",300), ("accBase",320), ("addBase",340)
  , ("expWire",400), ("recBase",500), ("numMults",3), ("nExp",6), ("nA",4) ]

private abbrev vb : GExpr := .var "bits"
private abbrev vg : GExpr := .var "gSep"
private abbrev vp : GExpr := .var "pieceLen"
private abbrev vq : GExpr := .var "qStart"
private abbrev vw : GExpr := .var "w"

def at' (e : VarEnv) : String :=
  s!"stride={(windowStrideE vw).eval e []} addrBase0={(rwAddrBaseE vb vg vp vq vw (.lit 0)).eval e []} addrBase1={(rwAddrBaseE vb vg vp vq vw (.lit 1)).eval e []} addrBase2={(rwAddrBaseE vb vg vp vq vw (.lit 2)).eval e []} ancBase0={(rwAncBaseE vb vg vp vq vw (.lit 0)).eval e []} ancBase1={(rwAncBaseE vb vg vp vq vw (.lit 1)).eval e []} ppLow0={(rwPpLowE vb vg vp vq vw (.lit 0)).eval e []} ppHigh0={(rwPpHighE vb vg vp vq vw (.lit 0)).eval e []}"

#eval at' FormalRV.Shor.Program.GE2021Paper.fullEnvG
#eval at' envB5
