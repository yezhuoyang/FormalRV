/-
  Compiles the EXACT patch text (fully inlined, no scratch helpers) and re-exports, so the
  proposed replacement blocks are checked verbatim rather than paraphrased.
-/
import FormalRV.Shor.Program.GE2021Paper

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open GExpr Circ

namespace FoldPatchText

open FormalRV.Shor.Program.GE2021Paper (ge2021Gadgets fullEnvG)

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2
private def nz (e : GExpr) : GPred := GPred.nonzero e

def patchGadgets : GadgetEnv :=
  [ { name := "foldMajChain", params := ["n","accBase","accStride","addBase","addStride","cin"]
    , doc := "relocMajChain with arbitrary strides and an explicit carry-in wire"
    , body := forRange "k" n0 (v "n")
                (ite (nz (v "k"))
                  (gc "cuccaroMAJ"
                    [ add (v "addBase") (mul (sub (v "k") n1) (v "addStride"))
                    , add (v "accBase") (mul (v "k") (v "accStride"))
                    , add (v "addBase") (mul (v "k") (v "addStride")) ])
                  (gc "cuccaroMAJ" [ v "cin", v "accBase", v "addBase" ])) }

  , { name := "foldUmaChainRev", params := ["n","accBase","accStride","addBase","addStride","cin"]
    , doc := "relocUmaChainRev with arbitrary strides and an explicit carry-in wire"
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
    , doc := "acc += add with the carry OUT into cout; the addend is preserved, cin returns to |0>"
    , body := ite (nz (v "n"))
                ( gc "foldMajChain"
                    [ v "n", v "accBase", v "accStride", v "addBase", v "addStride", v "cin" ]
                  ⨾ CX (add (v "addBase") (mul (sub (v "n") n1) (v "addStride"))) (v "cout")
                  ⨾ gc "foldUmaChainRev"
                    [ v "n", v "accBase", v "accStride", v "addBase", v "addStride", v "cin" ])
                skip }

  , { name := "runwayFoldIn", params := ["bits","gSep","pieceLen","base","ancBase"]
    , doc := "+r_p into the low gPad band of piece p+1, carry into a fresh |0> (fig:temp-register-fold)"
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
    , doc := "-r_p: the EXACT inverse of runwayFoldIn, by construction (`Circ.inv`)"
    , body := Circ.inv (gc "runwayFoldIn"
                [ v "bits", v "gSep", v "pieceLen", v "base", v "ancBase" ]) }

    -- ── the PATCHED `gMultiplyAddRwLoaded` body, verbatim ───────────────────
  , { name := "gMultiplyAddRwLoadedPATCHED"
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
  ] ++ ge2021Gadgets ++ gidneyGadgets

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
          (fun k => ser aenv ((vv, lo.eval env aenv + k) :: env) off b))
  | .forRangeDown vv hi b =>
      String.intercalate " "
        (((List.range (hi.eval env aenv)).reverse).map
          (fun k => ser aenv ((vv, k) :: env) off b))
  | .inv b       => "INV_NOT_INSTANTIATED" ++ ser aenv env off b
  | .call n _    => "CALL_" ++ n
  | .prim n _    => "PRIM_" ++ n

def emit (nm : String) (c : Circ) : IO Unit := do
  let i := Circ.instantiate patchGadgets arrs 200000 fullEnvG c
  IO.println ("#" ++ nm)
  IO.println ("@" ++ ser arrs fullEnvG 0 i)

def main : IO Unit := do
  emit "P_foldInP"  (gc "runwayFoldIn"  [v "bits", v "gSep", v "pieceLen", lit 0, lit 18])
  emit "P_foldOutP" (gc "runwayFoldOut" [v "bits", v "gSep", v "pieceLen", lit 0, lit 18])
  emit "P_maFoldMA" (gc "gMultiplyAddRwLoadedPATCHED"
    [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", lit 0, lit 0, lit 0, v "numWin", v "tSize", v "ctrl", v "cb" ])
  emit "P_maFoldMApass1" (gc "gMultiplyAddRwLoadedPATCHED"
    [ v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase"
    , v "addrZone", v "expWire", lit 0, lit 0, lit 1, v "numWin", v "tSize", v "ctrl", v "cb" ])
  emit "P_foldInBig"  (gc "runwayFoldIn"  [lit 6, lit 2, lit 5, lit 0, lit 33])
  emit "P_foldOutBig" (gc "runwayFoldOut" [lit 6, lit 2, lit 5, lit 0, lit 33])
  emit "P_foldInZero" (gc "runwayFoldIn"  [lit 6, lit 3, lit 3, lit 0, lit 18])

#eval main

end FoldPatchText
