import FormalRV.Shor.Program.GE2021Paper
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open GExpr Circ
namespace FoldCost
open FormalRV.Shor.Program.GE2021Paper
  (ge2021Gadgets fullEnvG ge2021FullShor env)

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2
private def nz (e : GExpr) : GPred := GPred.nonzero e

def foldOnly : GadgetEnv :=
  [ { name := "foldMajChain", params := ["n","accBase","accStride","addBase","addStride","cin"]
    , body := forRange "k" n0 (v "n")
                (ite (nz (v "k"))
                  (gc "cuccaroMAJ"
                    [ add (v "addBase") (mul (sub (v "k") n1) (v "addStride"))
                    , add (v "accBase") (mul (v "k") (v "accStride"))
                    , add (v "addBase") (mul (v "k") (v "addStride")) ])
                  (gc "cuccaroMAJ" [ v "cin", v "accBase", v "addBase" ])) }
  , { name := "foldUmaChainRev", params := ["n","accBase","accStride","addBase","addStride","cin"]
    , body := forRange "k" n0 (v "n")
                (ite (nz (sub (sub (v "n") n1) (v "k")))
                  (gc "cuccaroUMA"
                    [ add (v "addBase")
                          (mul (sub (sub (sub (v "n") n1) (v "k")) n1) (v "addStride"))
                    , add (v "accBase") (mul (sub (sub (v "n") n1) (v "k")) (v "accStride"))
                    , add (v "addBase") (mul (sub (sub (v "n") n1) (v "k")) (v "addStride")) ])
                  (gc "cuccaroUMA" [ v "cin", v "accBase", v "addBase" ])) }
  , { name := "carryOutAdder"
    , params := ["n","accBase","accStride","addBase","addStride","cin","cout"]
    , body := ite (nz (v "n"))
                ( gc "foldMajChain"
                    [ v "n", v "accBase", v "accStride", v "addBase", v "addStride", v "cin" ]
                  ⨾ CX (add (v "addBase") (mul (sub (v "n") n1) (v "addStride"))) (v "cout")
                  ⨾ gc "foldUmaChainRev"
                    [ v "n", v "accBase", v "accStride", v "addBase", v "addStride", v "cin" ])
                skip }
  , { name := "runwayFoldIn", params := ["bits","gSep","pieceLen","base","ancBase"]
    , body := forRange "p" n0
                (sub (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep")) n1)
                (gc "carryOutAdder"
                  [ sub (v "pieceLen") (v "gSep")
                  , add (add (v "base")
                             (mul (add (v "p") n1) (add (mul n2 (v "pieceLen")) n1))) n1
                  , n2
                  , add (add (add (v "base")
                                  (mul (v "p") (add (mul n2 (v "pieceLen")) n1)))
                             (mul n2 (v "gSep"))) n1
                  , n2
                  , add (v "ancBase") (mul n2 (v "p"))
                  , add (add (v "ancBase") (mul n2 (v "p"))) n1 ]) }
  , { name := "runwayFoldOut", params := ["bits","gSep","pieceLen","base","ancBase"]
    , body := Circ.inv (gc "runwayFoldIn"
                [ v "bits", v "gSep", v "pieceLen", v "base", v "ancBase" ]) }
  , { name := "gMultiplyAddRwLoaded"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","eBase"
                ,"eWin","m","pass","numWin","tSize","ctrl","cb"]
    , body :=
        gc "runwayFoldIn"
          [ v "bits", v "gSep", v "pieceLen"
          , (add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase"))))
          , add (add (v "pBase")
                     (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase"))))
                (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                     (add (mul n2 (v "pieceLen")) n1)) ]
        ⨾ forRange "k" n0 (v "numWin")
            (gc "gLaRwAtLoaded"
              [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen"
              , (add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase")))), (add (v "pBase") (mul (mod (add (add (v "m") (v "pass")) n1) n2) (sub (v "wBase") (v "pBase")))), v "addrZone", v "eBase", v "eWin", v "m", v "k", v "ctrl"
              , mul (add (mul (add (mul n2 (v "m")) (v "pass")) (v "numWin")) (v "k"))
                    (v "tSize")
              , v "cb" ])
        ⨾ gc "runwayFoldOut"
          [ v "bits", v "gSep", v "pieceLen"
          , (add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase"))))
          , add (add (v "pBase")
                     (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase"))))
                (mul (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                     (add (mul n2 (v "pieceLen")) n1)) ] }
  ]

def envNew : GadgetEnv := foldOnly ++ env

def mx : Circ := gc "gModExpRwLoaded"
  [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
  , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "tSize"
  , v "ctrl", v "cb", v "nA" ]

def rpt (nm : String) (g : GadgetEnv) (c : Circ) : IO Unit := do
  let i := Circ.instantiate g arrs 200000 fullEnvG c
  let x := Circ.cost fullEnvG arrs i
  let b := Circ.wireBound fullEnvG arrs i
  IO.println s!"{nm}: toff={x.toff} cliff={x.cliff} rot={x.rot} meas={x.meas} wireBound={b} wellTyped={i.wellTypedWithin b fullEnvG arrs} hasCall={i.hasCall} classicalOK={i.classicalOK}"

def main : IO Unit := do
  rpt "modexp   OLD" env    mx
  rpt "modexp   NEW" envNew mx
  rpt "fullShor OLD" env    ge2021FullShor
  rpt "fullShor NEW" envNew ge2021FullShor
  let wOld := (Circ.writeWires fullEnvG arrs (Circ.instantiate env arrs 200000 fullEnvG ge2021FullShor)).eraseDups
  let wNew := (Circ.writeWires fullEnvG arrs (Circ.instantiate envNew arrs 200000 fullEnvG ge2021FullShor)).eraseDups
  IO.println s!"writeWires OLD {wOld.length} NEW {wNew.length} added={(wNew.filter (fun q => !wOld.contains q)).mergeSort (· ≤ ·)}"
  IO.println s!"env wellFormed(new) = {envNew.wellFormed}"

#eval main
end FoldCost

namespace FoldCost2
open FoldCost
open FormalRV.Shor.Program.GE2021Paper (rwPredicted)

def rwLoadedToffNew (w bits W gSep pieceLen numMults numWin : Nat) : Nat :=
  let e : VarEnv :=
    [("w",w),("wExp",w-1),("wMul",1),("W",W),("bits",bits),("gSep",gSep),("pieceLen",pieceLen)
    ,("pBase",0),("wBase",4000),("addrZone",5000),("expWire",6000),("recBase",6500)
    ,("numMults",numMults),("numWin",numWin),("tSize",2^W),("ctrl",9000),("cb",0)
    ,("nA",numMults * (w - 1))]
  (Circ.cost e arrs
    (Circ.instantiate envNew arrs 200000 e (gc "gModExpRwLoaded"
      [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
      , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "tSize"
      , v "ctrl", v "cb", v "nA"]))).toff

def foldToff (bits gSep pieceLen : Nat) : Nat :=
  4 * (((bits + gSep - 1) / gSep) - 1) * (pieceLen - gSep)

#eval do
  let grid : List (Nat × Nat) := [(1,1),(1,3),(2,2),(3,2),(2,4)]
  grid.forM (fun q => do
    let nm := q.fst
    let nw := q.snd
    let got := rwLoadedToffNew 3 6 6 3 4 nm nw
    let want := nm * 2 * (nw * rwPredicted 3 6 3 4 + foldToff 6 3 4)
    IO.println s!"(numMults={nm}, numWin={nw}) got={got} want={want} match={got == want}")
  IO.println s!"rwPredicted 3 6 3 4 = {rwPredicted 3 6 3 4}, foldToff 6 3 4 = {foldToff 6 3 4}"
end FoldCost2
