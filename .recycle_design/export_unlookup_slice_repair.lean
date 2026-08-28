/-
EXPORT SNIPPET for `.recycle_design/validate_unlookup_slice_repair.py`.

Run through the lean-lsp `lean_run_code` tool (it is NOT part of the build; it defines the
REPAIRED gadgets locally and PREPENDS them to the shipped environment, which `GadgetEnv.find`
resolves first-match-wins, so the export is the shipped library with exactly two records
overridden).

Writes `.recycle_design/unlookup_slice_export.tsv`:  "name<TAB>s-expression" lines.
-/
import FormalRV.Shor.Program.GE2021Paper

open FormalRV.Shor.Program
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms

namespace SliceRepairExport

def v (s : String) : GExpr := .var s
def L (n : Nat) : GExpr := .lit n
def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args

/-- The shipped output-wire position expression, verbatim from `GidneyPrograms.lean:757-761`. -/
def posE : GExpr :=
  .add (.add (v "posBase") (.mul (v "segStride") (.div (v "i") (v "segLen"))))
       (.mul (v "posStride") (.mod (v "i") (v "segLen")))

/-- ★ THE REPAIR.  `ge2021Unlookup` with a 10th parameter `tOff`; the ONLY change to the body is
the band index handed to `maskedPhaseFlips`:
      i·2^(w/2)      →      tOff·(W·2^(w/2)) + i·2^(w/2)
-/
def unlookupFixed : GadgetDef :=
  { name := "ge2021Unlookup"
  , params := ["W","posBase","posStride","segLen","segStride","w","addrBase","ppLow","ppHigh","tOff"]
  , doc := "GE2021/Gidney2019 measured unlookup: SLICE-AWARE deferred-phase fixup"
  , body :=
      Circ.forRange "i" (L 0) (v "W") (Circ.seq (Circ.H posE) (Circ.measure posE posE))
      ⨾ gc "powerProduct" [.div (v "w") (L 2), v "addrBase", v "ppLow"]
      ⨾ gc "powerProduct" [.sub (v "w") (.div (v "w") (L 2)),
                           .add (v "addrBase") (.div (v "w") (L 2)), v "ppHigh"]
      ⨾ Circ.forRange "i" (L 0) (v "W")
          (Circ.cif posE
            (gc "maskedPhaseFlips"
              [ .div (v "w") (L 2), .sub (v "w") (.div (v "w") (L 2)), v "ppLow", v "ppHigh"
              , .add (.mul (v "tOff") (.mul (v "W") (.pow (L 2) (.div (v "w") (L 2)))))
                     (.mul (v "i") (.pow (L 2) (.div (v "w") (L 2)))) ]))
      ⨾ gc "powerProductRelease" [.div (v "w") (L 2), v "addrBase", v "ppLow"]
      ⨾ gc "powerProductRelease" [.sub (v "w") (.div (v "w") (L 2)),
                                  .add (v "addrBase") (.div (v "w") (L 2)), v "ppHigh"]
      ⨾ Circ.forRange "i" (L 0) (v "W") (Circ.cif posE (Circ.X posE)) }

/-- `gLaRunwayAt` with the 10th argument threaded.  Parameter list UNCHANGED. -/
def laRunwayFixed : GadgetDef :=
  { name := "gLaRunwayAt"
  , params := ["w","W","bits","gSep","pieceLen","addrBase","ancBase","ppLow","ppHigh","q"
              ,"ctrl","tOff","cb"]
  , doc := "GE2021 lookup-addition, slice-aware unlookup"
  , body :=
      gc "unaryQROMSegCoh"
        [ v "w", v "W", v "addrBase", v "ancBase", .add (v "q") (L 2), L 2
        , v "gSep", .add (.mul (L 2) (v "pieceLen")) (L 1)
        , v "ctrl", L 0, v "tOff", v "cb" ]
      ⨾ gc "gRunwayAdd" [ v "bits", v "gSep", v "pieceLen", v "q" ]
      ⨾ gc "ge2021Unlookup"
          [ v "W", .add (v "q") (L 2), L 2, v "gSep", .add (.mul (L 2) (v "pieceLen")) (L 1)
          , v "w", v "addrBase", v "ppLow", v "ppHigh", v "tOff" ] }

/-- ★ NEGATIVE CONTROL: the SAME repaired `ge2021Unlookup`, but the ONE call site forgets to
thread `tOff` (it passes the literal 0 — which is also exactly what `List.zip` truncation would
produce if the argument were simply dropped). -/
def laRunwayDropped : GadgetDef :=
  { laRunwayFixed with
    body :=
      gc "unaryQROMSegCoh"
        [ v "w", v "W", v "addrBase", v "ancBase", .add (v "q") (L 2), L 2
        , v "gSep", .add (.mul (L 2) (v "pieceLen")) (L 1)
        , v "ctrl", L 0, v "tOff", v "cb" ]
      ⨾ gc "gRunwayAdd" [ v "bits", v "gSep", v "pieceLen", v "q" ]
      ⨾ gc "ge2021Unlookup"
          [ v "W", .add (v "q") (L 2), L 2, v "gSep", .add (.mul (L 2) (v "pieceLen")) (L 1)
          , v "w", v "addrBase", v "ppLow", v "ppHigh", L 0 ] }

def envShipped : GadgetEnv := GE2021Paper.env
def envFixed   : GadgetEnv := unlookupFixed :: laRunwayFixed :: GE2021Paper.env
def envDropped : GadgetEnv := unlookupFixed :: laRunwayDropped :: GE2021Paper.env

/-- ★ THE SLICE-INDEXED `Tbar`.  Row = `tOff·(W·2^kL) + j·2^kL + l`; recover `tOff` by DIVISION
(exact, because `j < W` and `l < 2^kL` force the remainder below `W·2^kL`).  At `tOff = 0` this is
`tbarGE T kL kH` verbatim, so every existing row-0..(rows-1) fact is preserved. -/
def tbarGEAt (T : Nat → Nat) (kL kH W : Nat) : Nat → Nat := fun row =>
  let rows := W * 2 ^ kL
  tbarGE (fun a => T (row / rows + a)) kL kH (row % rows)

def arrsAt (W : Nat) : ArrEnv := ("Tbar", tbarGEAt tSrc 1 2 W) :: arrs

/-! ### scope-preserving S-expression serializer -/

partial def ser (aenv : ArrEnv) (e : VarEnv) (off : Nat) : Circ → String
  | .skip          => "(SKIP)"
  | .X q           => s!"(X {off + q.eval e aenv})"
  | .H q           => s!"(H {off + q.eval e aenv})"
  | .CX a b        => s!"(CX {off + a.eval e aenv} {off + b.eval e aenv})"
  | .CCX a b c     => s!"(CCX {off + a.eval e aenv} {off + b.eval e aenv} {off + c.eval e aenv})"
  | .Rz q k        => s!"(RZ {off + q.eval e aenv} {k.eval e aenv})"
  | .measure q c   => s!"(MEAS {off + q.eval e aenv} {off + c.eval e aenv})"
  | .cif c b       => s!"(CIF {off + c.eval e aenv} {ser aenv e off b})"
  | .ctrl q b      => s!"(CTRL {off + q.eval e aenv} {ser aenv e off b})"
  | .embed o b     => ser aenv e (off + o.eval e aenv) b
  | .seq a b       => s!"(SEQ {ser aenv e off a} {ser aenv e off b})"
  | .inv b         => s!"(INV {ser aenv e off b})"
  | .ite p a b     => if p.eval e aenv then ser aenv e off a else ser aenv e off b
  | .forRange _ _ _ _  => "(CALL residual-forRange)"
  | .forRangeH _ _ _ _ => "(CALL residual-forRangeH)"
  | .forRangeDown _ _ _ => "(CALL residual-forRangeDown)"
  | .call n _      => s!"(CALL {n})"
  | .prim n _      => s!"(PRIM {n})"

def emitS (genv : GadgetEnv) (aenv : ArrEnv) (e : VarEnv) (c : Circ) : String :=
  ser aenv e 0 (Circ.instantiate genv aenv 200000 e c)

/-! ### the two layouts -/

def laCall : Circ :=
  Circ.call "gLaRunwayAt"
    [ v "w", v "W", v "bits", v "gSep", v "pieceLen", v "addrBase", v "ancBase"
    , v "ppLow", v "ppHigh", v "q", v "ctrl", v "tOff", v "cb" ]

/-- w = 2, W = 3.  Cuccaro 0..4 (carry-in 0, acc 1,3, addend 2,4); output wires 2,4,7;
addr 8,9; anc 10,11; ctrl 12; ppLow 13,14; ppHigh 15,16. -/
def envA (tOff : Nat) : VarEnv :=
  [("w",2),("W",3),("bits",2),("gSep",2),("pieceLen",2)
  ,("addrBase",8),("ancBase",10),("ppLow",13),("ppHigh",15)
  ,("q",0),("ctrl",12),("tOff",tOff),("cb",0)]

/-- w = 3, W = 2 — the LIVE address width of `fullEnvG`.  Cuccaro 0..4; output 2,4;
addr 5,6,7; anc 8,9,10; ctrl 11; ppLow 12,13; ppHigh 14..17. -/
def envB (tOff : Nat) : VarEnv :=
  [("w",3),("W",2),("bits",2),("gSep",2),("pieceLen",2)
  ,("addrBase",5),("ancBase",8),("ppLow",12),("ppHigh",14)
  ,("q",0),("ctrl",11),("tOff",tOff),("cb",0)]

def slices : List Nat := (List.range 12).map (fun s => s * 32)

def lines : List String :=
  (slices.map (fun t =>
      s!"A_shipped_t{t}\t{emitS envShipped arrs (envA t) laCall}")) ++
  (slices.map (fun t =>
      s!"A_fixed_t{t}\t{emitS envFixed (arrsAt 3) (envA t) laCall}")) ++
  (slices.map (fun t =>
      s!"A_dropped_t{t}\t{emitS envDropped (arrsAt 3) (envA t) laCall}")) ++
  (slices.map (fun t =>
      s!"B_shipped_t{t}\t{emitS envShipped arrs (envB t) laCall}")) ++
  (slices.map (fun t =>
      s!"B_fixed_t{t}\t{emitS envFixed (arrsAt 2) (envB t) laCall}")) ++
  (slices.map (fun t =>
      s!"B_dropped_t{t}\t{emitS envDropped (arrsAt 2) (envB t) laCall}")) ++
  [ s!"TAB_T\t{(List.range 400).map tSrc}"
  , s!"TAB_Tbar_shipped\t{(List.range 64).map (tbarGE tSrc 1 2)}"
  , s!"TAB_Tbar_fixedA\t{(List.range 128).map (tbarGEAt tSrc 1 2 3)}"
  , s!"TAB_Tbar_fixedB\t{(List.range 128).map (tbarGEAt tSrc 1 2 2)}" ]

end SliceRepairExport

open SliceRepairExport in
#eval do
  IO.FS.writeFile "C:/Users/yezhu/Documents/FormalRV/.recycle_design/unlookup_slice_export.tsv"
    (String.intercalate "\n" lines)
  IO.println s!"lines={lines.length}"
