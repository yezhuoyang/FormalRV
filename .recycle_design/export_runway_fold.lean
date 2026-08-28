/-
  .recycle_design/export_runway_fold.lean — TRACK A numeric-validation export.

  Serialises, at `GE2021Paper.fullEnvG`:
    * the SHIPPED `gLaRwAtLoaded` / `gMultiplyAddRwLoaded` (baseline, no fold)
    * the PROPOSED `runwayFoldIn` / `runwayFoldOut` gadgets
    * the PROPOSED `gLaRwAtLoadedFold` (shipped body with the fold brackets)
    * perturbed variants, for the negative controls

  Run:  lake env lean .recycle_design/export_runway_fold.lean
-/
import FormalRV.Shor.Program.GE2021Paper

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open GExpr Circ

namespace FoldScratch

open FormalRV.Shor.Program.GE2021Paper (ge2021Gadgets fullEnvG)

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2
private def nz (e : GExpr) : GPred := GPred.nonzero e

/-! ## The proposed gadgets -/

-- pieceCount = ceil(bits/gSep)
private def pieceCount : GExpr := div (sub (add (v "bits") (v "gSep")) n1) (v "gSep")
-- pieceStride = 2*pieceLen + 1
private def pieceStride : GExpr := add (mul n2 (v "pieceLen")) n1
-- gPad = pieceLen - gSep
private def gPad : GExpr := sub (v "pieceLen") (v "gSep")

def foldGadgets : GadgetEnv :=
  [ -- `relocMajChain` generalised: arbitrary strides + an EXPLICIT carry-in wire.
    { name := "foldMajChain", params := ["n","accBase","accStride","addBase","addStride","cin"]
    , doc := "relocMajChain with strides and an explicit carry-in"
    , body := forRange "k" n0 (v "n")
                (ite (nz (v "k"))
                  (gc "cuccaroMAJ"
                    [ add (v "addBase") (mul (sub (v "k") n1) (v "addStride"))
                    , add (v "accBase") (mul (v "k") (v "accStride"))
                    , add (v "addBase") (mul (v "k") (v "addStride")) ])
                  (gc "cuccaroMAJ" [ v "cin", v "accBase", v "addBase" ])) }

  , { name := "foldUmaChainRev", params := ["n","accBase","accStride","addBase","addStride","cin"]
    , doc := "relocUmaChainRev with strides and an explicit carry-in"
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
    , doc := "acc += add, carry OUT into cout; addend preserved, cin restored"
    , body := ite (nz (v "n"))
                ( gc "foldMajChain"
                    [ v "n", v "accBase", v "accStride", v "addBase", v "addStride", v "cin" ]
                  ⨾ CX (add (v "addBase") (mul (sub (v "n") n1) (v "addStride"))) (v "cout")
                  ⨾ gc "foldUmaChainRev"
                    [ v "n", v "accBase", v "accStride", v "addBase", v "addStride", v "cin" ])
                skip }

  , { name := "runwayFoldIn", params := ["bits","gSep","pieceLen","base","ancBase"]
    , doc := "main.tex:678-682 / fig:temp-register-fold: +r_p into the low gPad band of piece p+1"
    , body := forRange "p" n0 (sub pieceCount n1)
                (gc "carryOutAdder"
                  [ gPad
                  , add (add (v "base") (mul (add (v "p") n1) pieceStride)) n1
                  , n2
                  , add (add (add (v "base") (mul (v "p") pieceStride)) (mul n2 (v "gSep"))) n1
                  , n2
                  , add (v "ancBase") (mul n2 (v "p"))
                  , add (add (v "ancBase") (mul n2 (v "p"))) n1 ]) }

  , { name := "runwayFoldOut", params := ["bits","gSep","pieceLen","base","ancBase"]
    , doc := "exact inverse of runwayFoldIn, by construction"
    , body := Circ.inv (gc "runwayFoldIn"
                [ v "bits", v "gSep", v "pieceLen", v "base", v "ancBase" ]) }

  -- ── perturbed variants, for the negative controls ─────────────────────────
  , { name := "runwayFoldInPerturb", params := ["bits","gSep","pieceLen","base","ancBase"]
    , doc := "NEGATIVE CONTROL: accumulator band shifted by ONE WIRE"
    , body := forRange "p" n0 (sub pieceCount n1)
                (gc "carryOutAdder"
                  [ gPad
                  , add (add (add (v "base") (mul (add (v "p") n1) pieceStride)) n1) n1  -- +1 wire
                  , n2
                  , add (add (add (v "base") (mul (v "p") pieceStride)) (mul n2 (v "gSep"))) n1
                  , n2
                  , add (v "ancBase") (mul n2 (v "p"))
                  , add (add (v "ancBase") (mul n2 (v "p"))) n1 ]) }

  , { name := "runwayFoldOutPerturb", params := ["bits","gSep","pieceLen","base","ancBase"]
    , body := Circ.inv (gc "runwayFoldInPerturb"
                [ v "bits", v "gSep", v "pieceLen", v "base", v "ancBase" ]) }

  -- ── the SHIPPED gLaRwAtLoaded body with the fold brackets added ───────────
  , { name := "gLaRwAtLoadedFold"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","srcBase","tgtBase","addrZone"
                ,"eBase","eWin","m","k","ctrl","tOff","cb"]
    , doc := "gLaRwAtLoaded with the paper's runway fold bracketing the windowing"
    , body :=
        gc "runwayFoldIn"
          [ v "bits", v "gSep", v "pieceLen", v "srcBase"
          , add (v "srcBase") (mul pieceCount pieceStride) ]
        ⨾ gc "gLaRwAtLoaded"
          [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "srcBase"
          , v "tgtBase", v "addrZone", v "eBase", v "eWin", v "m", v "k", v "ctrl"
          , v "tOff", v "cb" ]
        ⨾ gc "runwayFoldOut"
          [ v "bits", v "gSep", v "pieceLen", v "srcBase"
          , add (v "srcBase") (mul pieceCount pieceStride) ] }

  -- NEGATIVE CONTROL: fold in, never fold out
  , { name := "gLaRwAtLoadedFoldNoOut"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","srcBase","tgtBase","addrZone"
                ,"eBase","eWin","m","k","ctrl","tOff","cb"]
    , body :=
        gc "runwayFoldIn"
          [ v "bits", v "gSep", v "pieceLen", v "srcBase"
          , add (v "srcBase") (mul pieceCount pieceStride) ]
        ⨾ gc "gLaRwAtLoaded"
          [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "srcBase"
          , v "tgtBase", v "addrZone", v "eBase", v "eWin", v "m", v "k", v "ctrl"
          , v "tOff", v "cb" ] }

  -- ★ THE PAPER'S PLACEMENT: main.tex:680 "before performing a MULTIPLY-ADD".  One fold per
  --   multiply-add, bracketing the whole `numWin` loop -- NOT one per lookup-addition.
  , { name := "gMultiplyAddRwLoadedFoldMA"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","eBase"
                ,"eWin","m","pass","numWin","tSize","ctrl","cb"]
    , body :=
        gc "runwayFoldIn"
          [ v "bits", v "gSep", v "pieceLen"
          , add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase")))
          , add (add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase"))))
                (mul pieceCount pieceStride) ]
        ⨾ forRange "k" n0 (v "numWin")
            (gc "gLaRwAtLoaded"
              [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen"
              , (add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase"))))
              , (add (v "pBase") (mul (mod (add (add (v "m") (v "pass")) n1) n2) (sub (v "wBase") (v "pBase"))))
              , v "addrZone", v "eBase", v "eWin", v "m", v "k", v "ctrl"
              , mul (add (mul (add (mul n2 (v "m")) (v "pass")) (v "numWin")) (v "k")) (v "tSize")
              , v "cb" ])
        ⨾ gc "runwayFoldOut"
          [ v "bits", v "gSep", v "pieceLen"
          , add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase")))
          , add (add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase"))))
                (mul pieceCount pieceStride) ] }

  -- the shipped `gMultiplyAddRwLoaded` with `gLaRwAtLoadedFold` in place of `gLaRwAtLoaded`
  , { name := "gMultiplyAddRwLoadedFold"
    , params := ["wExp","wMul","W","bits","gSep","pieceLen","pBase","wBase","addrZone","eBase"
                ,"eWin","m","pass","numWin","tSize","ctrl","cb"]
    , body := forRange "k" n0 (v "numWin")
                (gc "gLaRwAtLoadedFold"
                  [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen"
                  , (add (v "pBase") (mul (mod (add (v "m") (v "pass")) n2) (sub (v "wBase") (v "pBase"))))
                  , (add (v "pBase") (mul (mod (add (add (v "m") (v "pass")) n1) n2) (sub (v "wBase") (v "pBase"))))
                  , v "addrZone", v "eBase", v "eWin", v "m", v "k", v "ctrl"
                  , mul (add (mul (add (mul n2 (v "m")) (v "pass")) (v "numWin")) (v "k"))
                        (v "tSize")
                  , v "cb" ]) }

  -- the RELOC CROSS-CHECK: foldMajChain at stride 1 with cin = addBase+n must equal relocMajChain
  , { name := "relocMajChainViaFold", params := ["n","accBase","addBase"]
    , body := gc "foldMajChain"
                [ v "n", v "accBase", n1, v "addBase", n1, add (v "addBase") (v "n") ] }
  , { name := "relocUmaChainRevViaFold", params := ["n","accBase","addBase"]
    , body := gc "foldUmaChainRev"
                [ v "n", v "accBase", n1, v "addBase", n1, add (v "addBase") (v "n") ] }
  ] ++ ge2021Gadgets ++ gidneyGadgets

/-! ## Serialiser -/

private partial def ser (aenv : ArrEnv) (env : VarEnv) (off : Nat) : Circ → String
  | .skip        => ""
  | .X q         => s!"(X {off + q.eval env aenv})"
  | .CX a b      => s!"(CX {off + a.eval env aenv} {off + b.eval env aenv})"
  | .CCX a b c   => s!"(CCX {off + a.eval env aenv} {off + b.eval env aenv} {off + c.eval env aenv})"
  | .H q         => s!"(H {off + q.eval env aenv})"
  | .Rz q k      => s!"(RZ {off + q.eval env aenv} {k.eval env aenv})"
  | .measure q c => s!"(MEAS {off + q.eval env aenv} {off + c.eval env aenv})"
  | .cif c b     => s!"(CIF {off + c.eval env aenv} {ser aenv env off b})"
  | .ctrl q b    => s!"(CTRL {off + q.eval env aenv} {ser aenv env off b})"
  | .embed o b   => ser aenv env (off + o.eval env aenv) b
  | .seq a b     =>
      let l := ser aenv env off a
      let r := ser aenv env off b
      if l == "" then r else if r == "" then l else l ++ " " ++ r
  | .ite p a b   => if p.eval env aenv then ser aenv env off a else ser aenv env off b
  | .forRange vv lo hi b | .forRangeH vv lo hi b =>
      String.intercalate " "
        ((List.range (hi.eval env aenv - lo.eval env aenv)).map
          (fun k => ser aenv ((vv, lo.eval env aenv + k) :: env) off b)) |>.trim
  | .forRangeDown vv hi b =>
      String.intercalate " "
        (((List.range (hi.eval env aenv)).reverse).map
          (fun k => ser aenv ((vv, k) :: env) off b)) |>.trim
  | .inv b       => "INV_NOT_INSTANTIATED" ++ ser aenv env off b
  | .call n _    => "CALL_" ++ n
  | .prim n _    => "PRIM_" ++ n

def emit (nm : String) (c : Circ) : IO Unit := do
  let i := Circ.instantiate foldGadgets arrs 200000 fullEnvG c
  IO.println ("#" ++ nm)
  IO.println ("@" ++ ser arrs fullEnvG 0 i)

/-! ## The exports -/

-- one window's loaded runway lookup-add, m=0 pass=0 => src=pBase(0), tgt=wBase(20)
private def laArgs (nm : String) (k : Nat) : Circ :=
  gc nm [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen"
        , lit 0, lit 20, v "addrZone", v "expWire", lit 0, lit 0, lit k, v "ctrl"
        , mul (lit k) (v "tSize"), v "cb" ]

def main : IO Unit := do
  emit "laBase0"      (laArgs "gLaRwAtLoaded"          0)
  emit "laBase1"      (laArgs "gLaRwAtLoaded"          1)
  emit "laFold0"      (laArgs "gLaRwAtLoadedFold"      0)
  emit "laFold1"      (laArgs "gLaRwAtLoadedFold"      1)
  emit "laFoldNoOut0" (laArgs "gLaRwAtLoadedFoldNoOut" 0)
  emit "foldInP"      (gc "runwayFoldIn"
                        [ v "bits", v "gSep", v "pieceLen", lit 0, lit 18 ])
  emit "foldOutP"     (gc "runwayFoldOut"
                        [ v "bits", v "gSep", v "pieceLen", lit 0, lit 18 ])
  emit "foldInW"      (gc "runwayFoldIn"
                        [ v "bits", v "gSep", v "pieceLen", lit 20, lit 38 ])
  emit "foldOutW"     (gc "runwayFoldOut"
                        [ v "bits", v "gSep", v "pieceLen", lit 20, lit 38 ])
  emit "foldInPerturb"  (gc "runwayFoldInPerturb"
                        [ v "bits", v "gSep", v "pieceLen", lit 0, lit 18 ])
  emit "foldOutPerturb" (gc "runwayFoldOutPerturb"
                        [ v "bits", v "gSep", v "pieceLen", lit 0, lit 18 ])
  -- the reloc cross-check pair, n = 4
  emit "relocMajRef"  (gc "relocMajChain"         [lit 4, lit 100, lit 200])
  emit "relocMajFold" (gc "relocMajChainViaFold"  [lit 4, lit 100, lit 200])
  emit "relocUmaRef"  (gc "relocUmaChainRev"      [lit 4, lit 100, lit 200])
  emit "relocUmaFold" (gc "relocUmaChainRevViaFold" [lit 4, lit 100, lit 200])
  -- a bigger-gPad instance: bits=6 gSep=2 pieceLen=5 => pieceCount=3, gPad=3, stride=11
  emit "foldInBig"    (gc "runwayFoldIn"  [lit 6, lit 2, lit 5, lit 0, lit 33])
  emit "foldOutBig"   (gc "runwayFoldOut" [lit 6, lit 2, lit 5, lit 0, lit 33])
  -- gPad = 0 degenerate guard: pieceLen = gSep
  emit "foldInZero"   (gc "runwayFoldIn"  [lit 6, lit 3, lit 3, lit 0, lit 18])
  -- the WHOLE shipped modexp, for the ancilla-room census
  emit "modexpShipped" (gc "gModExpRwLoaded"
    [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", v "recBase", v "numMults", v "numWin", v "tSize"
    , v "ctrl", v "cb", v "nA" ])
  -- one full multiply-add (both windows), baseline and folded
  emit "maBase" (gc "gMultiplyAddRwLoaded"
    [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", lit 0, lit 0, lit 0, v "numWin", v "tSize", v "ctrl", v "cb" ])
  emit "maFold" (gc "gMultiplyAddRwLoadedFold"
    [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", lit 0, lit 0, lit 0, v "numWin", v "tSize", v "ctrl", v "cb" ])
  emit "maFoldMA" (gc "gMultiplyAddRwLoadedFoldMA"
    [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", lit 0, lit 0, lit 0, v "numWin", v "tSize", v "ctrl", v "cb" ])
  -- pass = 1 => src = wBase, so the fold must move to the OTHER register and ITS ancillas
  emit "maFoldMApass1" (gc "gMultiplyAddRwLoadedFoldMA"
    [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", lit 0, lit 0, lit 1, v "numWin", v "tSize", v "ctrl", v "cb" ])

#eval main

/-! ## Costs -/

private def costOf (c : Circ) : String :=
  let x := Circ.cost fullEnvG arrs (Circ.instantiate foldGadgets arrs 200000 fullEnvG c)
  s!"toff={x.toff} cliff={x.cliff} rot={x.rot} meas={x.meas}"

private def cFoldIn  : Circ := gc "runwayFoldIn"  [v "bits", v "gSep", v "pieceLen", lit 0, lit 18]
private def cFoldOut : Circ := gc "runwayFoldOut" [v "bits", v "gSep", v "pieceLen", lit 0, lit 18]

def costs : IO Unit := do
  IO.println ("COST laBase0  " ++ costOf (laArgs "gLaRwAtLoaded" 0))
  IO.println ("COST laFold0  " ++ costOf (laArgs "gLaRwAtLoadedFold" 0))
  IO.println ("COST foldInP  " ++ costOf cFoldIn)
  IO.println ("COST foldOutP " ++ costOf cFoldOut)

#eval costs

end FoldScratch
