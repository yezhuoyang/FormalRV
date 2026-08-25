/-
  scripts/GE2021ColumnCensus.lean — ⚠ PROBE, NOT A SHIPPED COLUMN.

  MEASURES every `resource` block of `60_GE2021.prog` against the CIRCUIT the same file parses to,
  on all five `specCostOK`-constrained keys, at a point that the block's OWN `requires` admits.

  ⚠⚠ THE INSTRUMENT IS A SECOND IMPLEMENTATION AND IS THEREFORE CALIBRATED FIRST.  `SExpr.evalF` is
  ℂ-valued and `noncomputable`, so nothing can `#eval` it.  `evalZ` below is a ℤ shadow of it, arm
  for arm.  A shadow that drifts would report a fiction, so §A runs it on the FIVE columns Lean has
  already PROVED (`gRunwayAdd` §11, `powerProduct` §12, `maskedPhaseFlips` §13, `mulInPlaceConst`
  §14, `unaryQROMSegCoh` §15): there the spec side and the circuit side are equal BY THEOREM, so any
  disagreement is the instrument's, not the artifact's.

  ⚠ `evalZ` works in ℤ, NOT ℕ.  `evalF`'s `.sub` is ℂ subtraction and only `toN` clamps, so a ℕ
  shadow would silently monus a negative to `0` — the exact trap this campaign already paid for.

  ⚠ NOT in the build graph; imports nothing from `Audit/GidneyEkera2021/`, and re-reads the `.prog`
  itself, so it never contends with the agent that owns `ResourceProof.lean`.
-/
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamFromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

open FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec
-- ⚠ `Circ`/`Cost`/`ArrEnv` live HERE, not in `FormalRV.QParam` — `GateLang.lean` is misfiled under
--   `Shor/`.  Without this `open` every name below elaborates as an autoImplicit and measures nothing.
open FormalRV.Shor.Program.GateLang

namespace GECensus

prog_env geG   from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
prog_def geTop from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
qparmspec_defs geD from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

qparmspec_def rTop     from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "ge2021Ideal"
qparmspec_def rQROM    from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "unaryQROMSegCoh"
qparmspec_def rUnlook  from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "ge2021Unlookup"
qparmspec_def rLaRun   from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gLaRunwayAt"
qparmspec_def rLaRwAt  from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gLaRwAtLoaded"
qparmspec_def rMulAdd  from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gMultiplyAddRwLoaded"
qparmspec_def rModExp  from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gModExpIdealLoaded"
qparmspec_def rIQFT    from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gIdealIQFT"
qparmspec_def rCoset   from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "cosetPrepFromZero"
-- the five ALREADY-PROVED columns, used to calibrate the instrument
qparmspec_def rRunAdd  from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gRunwayAdd"
qparmspec_def rPP      from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "powerProduct"
qparmspec_def rMPF     from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "maskedPhaseFlips"
qparmspec_def rMul     from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "mulInPlaceConst"
qparmspec_def rMulLow  from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "mulFromLowConst"

/-! ## THE ℤ SHADOW OF `SExpr.evalF` — arm for arm against `QParamExpr.lean:380`. -/

structure ZCtx where
  vars : List (String × Int)
  arrs : List (String × (Nat → Int))

def ZCtx.look (c : ZCtx) (s : String) : Int :=
  match c.vars.find? (fun p => p.1 == s) with | some p => p.2 | none => 0

def ZCtx.lookArr (c : ZCtx) (nm : String) (j : Nat) : Int :=
  match c.arrs.find? (fun p => p.1 == nm) with | some p => p.2 j | none => 0

def ZCtx.wv (c : ZCtx) (v : String) (x : Int) : ZCtx := { c with vars := (v, x) :: c.vars }

/-- `toN` on the ℤ side: `evalF`'s `toN z = (⌊z.re⌋).toNat`, i.e. a CLAMP at zero. -/
def zN (x : Int) : Nat := x.toNat

def zcmp : CmpOp → Int → Int → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y
  | .gt, x, y => x > y
  | .ge, x, y => x ≥ y

mutual

def evalZ (de : DefEnv) : Nat → ZCtx → SExpr → Int
  | _, c, .var s        => c.look s
  | _, _, .lit n        => (n : Int)
  | f, c, .neg a        => -(evalZ de f c a)
  | f, c, .add a b      => evalZ de f c a + evalZ de f c b
  | f, c, .sub a b      => evalZ de f c a - evalZ de f c b
  | f, c, .mul a b      => evalZ de f c a * evalZ de f c b
  | f, c, .div a b      => let y := evalZ de f c b; if y = 0 then 0 else Int.tdiv (evalZ de f c a) y
  | f, c, .fdiv a b     =>
      let x := evalZ de f c a; let y := evalZ de f c b
      if y = 0 then 0 else Int.fdiv x y
  | f, c, .mod a b      =>
      let x := evalZ de f c a; let y := evalZ de f c b
      if y = 0 then 0 else Int.emod x y
  | f, c, .pow a b      => (evalZ de f c a) ^ (zN (evalZ de f c b))
  | f, c, .shr a b      => Int.fdiv (evalZ de f c a) (2 ^ (zN (evalZ de f c b)))
  | f, c, .max a b      => let x := evalZ de f c a; let y := evalZ de f c b; if x ≤ y then y else x
  | f, c, .min a b      => let x := evalZ de f c a; let y := evalZ de f c b; if x ≤ y then x else y
  | f, c, .xor a b      => ((Nat.xor (zN (evalZ de f c a)) (zN (evalZ de f c b)) : Nat) : Int)
  | f, c, .sum v bd bo  =>
      let n := zN (evalZ de f c bd)
      (List.range n).foldl (fun acc k => acc + evalZ de f (c.wv v (k : Int)) bo) 0
  | f, c, .prod v bd bo =>
      let n := zN (evalZ de f c bd)
      (List.range n).foldl (fun acc k => acc * evalZ de f (c.wv v (k : Int)) bo) 1
  | f, c, .isqrt a      => ((Nat.sqrt (zN (evalZ de f c a)) : Nat) : Int)
  | f, c, .ilog2 a      => ((Nat.log 2 (zN (evalZ de f c a)) : Nat) : Int)
  | f, c, .floorE a     => evalZ de f c a
  | f, c, .idx nm i     => c.lookArr nm (zN (evalZ de f c i))
  | f, c, .iteCmp op l r a b =>
      if zcmp op (evalZ de f c l) (evalZ de f c r) then evalZ de f c a else evalZ de f c b
  | 0,     _, .app _ _  => 0
  | (f+1), c, .app nm args =>
      match de.find? (fun p => p.1 == nm) with
      | none => 0
      | some (_, d) =>
          let vals := args.map (fun a => evalZ de f c a)
          evalZ de f { c with vars := (d.params.zip vals) ++ c.vars } d.body
  -- ⚠ every remaining arm is ANALYTIC (sqrt/log/exp/sin/cos/pi/omega/iota/amp/bandRead/appFun).
  --   None occurs in a GE2021 `resource` or `requires` line; `-1` is a LOUD sentinel so a silent
  --   `0` can never be mistaken for a measurement.
  | _, _, _             => -999999

def holdsZ (de : DefEnv) : Nat → ZCtx → SProp' → Bool
  | _, _, .tt          => true
  | _, _, .ff          => false
  | f, c, .cmp op l r  => zcmp op (evalZ de f c l) (evalZ de f c r)
  | f, c, .not p       => !(holdsZ de f c p)
  | f, c, .and l r     => holdsZ de f c l && holdsZ de f c r
  | f, c, .or  l r     => holdsZ de f c l || holdsZ de f c r
  | f, c, .imp l r     => !(holdsZ de f c l) || holdsZ de f c r
  | f, c, .iff l r     => holdsZ de f c l == holdsZ de f c r
  | f, c, .allLt v bd bo =>
      (List.range (zN (evalZ de f c bd))).all (fun k => holdsZ de f (c.wv v (k : Int)) bo)
  | f, c, .exLt v bd bo =>
      (List.range (zN (evalZ de f c bd))).any (fun k => holdsZ de f (c.wv v (k : Int)) bo)
  | _, _, .allAmp _ _  => false

end

/-! ## THE REPORT -/

def fiveKeys : List (ResKey × String) :=
  [(.toffoli, "toffoli"), (.t, "t"), (.clifford, "clifford"), (.rot, "rot"), (.meas, "meas")]

def specKey (r : SpecBlock) (k : ResKey) (c : ZCtx) : Option Int :=
  (r.resource.find? (fun p => p.1 == k)).map (fun p => evalZ geD 48 c p.2)

def costKey : Cost → ResKey → Int
  | cst, .toffoli  => (cst.toff : Int)
  | cst, .t        => (cst.t : Int)
  | cst, .clifford => (cst.cliff : Int)
  | cst, .rot      => (cst.rot : Int)
  | cst, .meas     => (cst.meas : Int)
  | _,   _         => -1

/-- one column, measured: the `requires` verdict, then the five keys side by side. -/
def report (label : String) (r : SpecBlock) (c : ZCtx) (aenv : ArrEnv) (fuel : Nat)
    (subject : Circ) : IO Unit := do
  IO.println s!"── {label}"
  IO.println s!"   binders          : {r.binders.map (fun b => b.1)}"
  IO.println s!"   requires HOLDS?  : {holdsZ geD 48 c r.requires}"
  let el := elabAt geG aenv fuel [] subject
  IO.println s!"   elaborated       : hasCall={el.hasCall}"
  match Circ.cost? [] aenv el with
  | none => IO.println "   ⚠ CIRCUIT REFUSED TO PRICE (cost? = none) — no comparison possible"
  | some cst => do
      IO.println s!"   circuit          : toff={cst.toff} t={cst.t} cliff={cst.cliff} rot={cst.rot} meas={cst.meas}"
      let mut verdict := "AGREE"
      for (k, nm) in fiveKeys do
        match specKey r k c with
        | none   => IO.println s!"     {nm}: ⚠ KEY ABSENT from the block"; verdict := "KEY-ABSENT"
        | some s =>
            let cv := costKey cst k
            if s == cv then IO.println s!"     {nm}: spec={s}  circuit={cv}   ✓"
            else do
              IO.println s!"     {nm}: spec={s}  circuit={cv}   ✗ DIVERGE by {cv - s}"
              verdict := "DIVERGE"
      IO.println s!"   VERDICT          : {verdict}"

/-- the two witness tables — deliberately NOT bit-symmetric. -/
def tT   : Nat → Nat := fun j => (7 * j + 3) % 8
def tTb  : Nat → Nat := fun j => (5 * j + 2) % 4
def aenvBoth : ArrEnv := [("T", tT), ("Tbar", tTb)]
def zarrs : List (String × (Nat → Int)) :=
  [("T", fun j => (tT j : Int)), ("Tbar", fun j => (tTb j : Int))]

def zc (vs : List (String × Int)) : ZCtx := { vars := vs, arrs := zarrs }

def L (n : Nat) : GExpr := .lit n

end GECensus

/-! ## §A CALIBRATION — the FIVE columns Lean has already PROVED.
    ⚠ If the shadow disagrees here, the shadow is wrong; nothing below it means anything. -/

open GECensus in
#eval show IO Unit from do
  IO.println "════ §A CALIBRATION (these five are PROVED columns — spec = circuit BY THEOREM) ════"
  report "gRunwayAdd(4,2,2,0)  [§11 PROVED]" rRunAdd
    (zc [("dim",64),("bits",4),("gSep",2),("pieceLen",2),("runBase",0),("p",0),("x",0),("y",0)])
    aenvBoth 40 (Circ.call "gRunwayAdd" [L 4, L 2, L 2, L 0] MapExpr.idM)
  report "powerProduct(3,0,8)  [§12 PROVED]" rPP
    (zc [("dim",64),("k",3),("addrBase",0),("ppBase",8),("a",0),("S",0)])
    aenvBoth 40 (Circ.call "powerProduct" [L 3, L 0, L 8] MapExpr.idM)
  report "maskedPhaseFlips(2,2,0,4,0)  [§13 PROVED]" rMPF
    (zc [("dim",64),("kL",2),("kH",2),("ppLow",0),("ppHigh",4),("tOff",0),("u",0),("v",0)])
    aenvBoth 40 (Circ.call "maskedPhaseFlips" [L 2, L 2, L 0, L 4, L 0] MapExpr.idM)
  report "mulInPlaceConst(4,3,11,0,4,8)  [§14 PROVED]" rMul
    (zc [("dim",64),("bits",4),("cst",3),("cstInv",11),("regBase",0),("accBase",4),("addBase",8),("x",0)])
    aenvBoth 60 (Circ.call "mulInPlaceConst" [L 4, L 3, L 11, L 0, L 4, L 8] MapExpr.idM)
  report "unaryQROMSegCoh d=2 (§15c's own point)  [§15 PROVED]" rQROM
    (zc [("dim",64),("d",2),("W",3),("addrBase",0),("ancBase",4),("posBase",20),("posStride",1),
         ("segLen",2),("segStride",3),("ctrl",30),("base",5),("tOff",0),("cb",0),("a",0)])
    [("T", tT)] 26
    (Circ.call "unaryQROMSegCoh"
      [L 2, L 3, L 0, L 4, L 20, L 1, L 2, L 3, L 30, L 5, L 0, L 0] MapExpr.idM)

/-! ## §A′ ⚠⚠ NEGATIVE CONTROL ON THE INSTRUMENT — it must be ABLE to print `✗`.
    A reporter that only ever prints `✓` is a tally, not a measurement.  Two controls:
    (1) the TABLE-BLIND context (`arrs := []`) — the `harr`-absent defect, made numeric;
    (2) a deliberately WRONG parameter fed to the spec side only. -/

open GECensus in
#eval show IO Unit from do
  IO.println "════ §A′ NEGATIVE CONTROLS ON THE INSTRUMENT ════"
  report "⚠ CONTROL 1: maskedPhaseFlips with a TABLE-BLIND spec ctx (arrs := [])" rMPF
    { vars := [("dim",64),("kL",2),("kH",2),("ppLow",0),("ppHigh",4),("tOff",0),("u",0),("v",0)],
      arrs := [] }
    aenvBoth 40 (Circ.call "maskedPhaseFlips" [L 2, L 2, L 0, L 4, L 0] MapExpr.idM)
  report "⚠ CONTROL 2: powerProduct spec read at k=4 against the k=3 circuit" rPP
    (zc [("dim",64),("k",4),("addrBase",0),("ppBase",8),("a",0),("S",0)])
    aenvBoth 40 (Circ.call "powerProduct" [L 3, L 0, L 8] MapExpr.idM)
  report "⚠ CONTROL 3: gIdealIQFT at the point §10 quotes — (2,0,3,2)" rIQFT
    (zc [("dim",64),("wExp",2),("expWire",0),("numMults",3),("nA",2),("e",0)])
    aenvBoth 40 (Circ.call "gIdealIQFT" [L 2, L 0, L 3, L 2] MapExpr.idM)

/-! ## §B THE OPEN COLUMNS, MEASURED INSIDE THEIR OWN `requires` -/

open GECensus in
#eval show IO Unit from do
  IO.println "════ §B THE OPEN COLUMNS ════"

  -- ge2021Unlookup(W, posBase, posStride, segLen, segStride, w, addrBase, ppLow, ppHigh, tOff, cb)
  report "ge2021Unlookup W=3 w=2 tOff=0" rUnlook
    (zc [("dim",64),("W",3),("posBase",20),("posStride",1),("segLen",2),("segStride",3),
         ("w",2),("addrBase",0),("ppLow",2),("ppHigh",4),("tOff",0),("cb",0),("a",0),("i",0)])
    aenvBoth 60
    (Circ.call "ge2021Unlookup" [L 3, L 20, L 1, L 2, L 3, L 2, L 0, L 2, L 4, L 0, L 0] MapExpr.idM)
  report "ge2021Unlookup W=5 w=4 tOff=1" rUnlook
    (zc [("dim",64),("W",5),("posBase",20),("posStride",1),("segLen",2),("segStride",3),
         ("w",4),("addrBase",0),("ppLow",4),("ppHigh",8),("tOff",1),("cb",0),("a",0),("i",0)])
    aenvBoth 60
    (Circ.call "ge2021Unlookup" [L 5, L 20, L 1, L 2, L 3, L 4, L 0, L 4, L 8, L 1, L 0] MapExpr.idM)

  -- gLaRunwayAt(w, W, bits, gSep, pieceLen, addrBase, ancBase, ppLow, ppHigh, runBase, ctrl, tOff, cb)
  report "gLaRunwayAt w=2 W=3 bits=4 gSep=2 pieceLen=2 tOff=0" rLaRun
    (zc [("dim",64),("w",2),("W",3),("bits",4),("gSep",2),("pieceLen",2),("addrBase",10),
         ("ancBase",12),("ppLow",14),("ppHigh",16),("runBase",0),("ctrl",18),("tOff",0),("cb",0),
         ("a",0)])
    aenvBoth 80
    (Circ.call "gLaRunwayAt" [L 2, L 3, L 4, L 2, L 2, L 10, L 12, L 14, L 16, L 0, L 18, L 0, L 0]
      MapExpr.idM)

  -- gLaRwAtLoaded(wExp,wMul,W,bits,gSep,pieceLen,srcBase,tgtBase,addrZone,eBase,eWin,m,k,ctrl,tOff,cb)
  report "gLaRwAtLoaded wExp=1 wMul=1 W=3 k=0 m=0" rLaRwAt
    (zc [("dim",64),("wExp",1),("wMul",1),("W",3),("bits",4),("gSep",2),("pieceLen",2),
         ("srcBase",0),("tgtBase",10),("addrZone",20),("eBase",28),("eWin",0),("m",0),("k",0),
         ("ctrl",30),("tOff",0),("cb",0),("e",0)])
    aenvBoth 100
    (Circ.call "gLaRwAtLoaded"
      [L 1, L 1, L 3, L 4, L 2, L 2, L 0, L 10, L 20, L 28, L 0, L 0, L 0, L 30, L 0, L 0]
      MapExpr.idM)

  -- gMultiplyAddRwLoaded(wExp,wMul,W,bits,gSep,pieceLen,pBase,wBase,addrZone,eBase,eWin,m,pass,
  --                      numWin,numWinMul,tSize,ctrl,cb)
  report "gMultiplyAddRwLoaded wExp=1 wMul=1 numWinMul=4 pass=0 m=0" rMulAdd
    (zc [("dim",64),("wExp",1),("wMul",1),("W",3),("bits",4),("gSep",2),("pieceLen",2),
         ("pBase",0),("wBase",10),("addrZone",20),("eBase",52),("eWin",0),("m",0),("pass",0),
         ("numWin",1),("numWinMul",4),("tSize",8),("ctrl",53),("cb",0)])
    aenvBoth 120
    (Circ.call "gMultiplyAddRwLoaded"
      [L 1, L 1, L 3, L 4, L 2, L 2, L 0, L 10, L 20, L 52, L 0, L 0, L 0, L 1, L 4, L 8, L 53, L 0]
      MapExpr.idM)

  -- gModExpIdealLoaded(wExp,wMul,W,bits,gSep,pieceLen,pBase,wBase,addrZone,expWire,recBase,
  --                    numMults,numWin,numWinMul,tSize,ctrl,cb,nA)
  report "gModExpIdealLoaded numMults=2 numWinMul=4" rModExp
    (zc [("dim",64),("wExp",1),("wMul",1),("W",3),("bits",4),("gSep",2),("pieceLen",2),
         ("pBase",0),("wBase",10),("addrZone",20),("expWire",52),("recBase",56),("numMults",2),
         ("numWin",1),("numWinMul",4),("tSize",8),("ctrl",54),("cb",0),("nA",1)])
    aenvBoth 140
    (Circ.call "gModExpIdealLoaded"
      [L 1, L 1, L 3, L 4, L 2, L 2, L 0, L 10, L 20, L 52, L 56, L 2, L 1, L 4, L 8, L 54, L 0, L 1]
      MapExpr.idM)

  -- gIdealIQFT(wExp, expWire, numMults, nA) — INSIDE the requires this time
  report "gIdealIQFT (wExp,expWire,numMults,nA) = (2,0,3,4)" rIQFT
    (zc [("dim",64),("wExp",2),("expWire",0),("numMults",3),("nA",4),("e",0)])
    aenvBoth 40 (Circ.call "gIdealIQFT" [L 2, L 0, L 3, L 4] MapExpr.idM)
  report "gIdealIQFT (wExp,expWire,numMults,nA) = (4,0,2,4)" rIQFT
    (zc [("dim",64),("wExp",4),("expWire",0),("numMults",2),("nA",4),("e",0)])
    aenvBoth 40 (Circ.call "gIdealIQFT" [L 4, L 0, L 2, L 4] MapExpr.idM)

  -- cosetPrepFromZero(bits, cm, N, Ninv, k, regBase, accBase, addBase) — RE-OPENED by 50b5e466
  report "cosetPrepFromZero bits=4 cm=2 N=3 Ninv=11 k=1  [RE-OPENED §14j]" rCoset
    (zc [("dim",64),("bits",4),("cm",2),("N",3),("Ninv",11),("k",1),("regBase",0),("accBase",4),
         ("addBase",8)])
    aenvBoth 80
    (Circ.call "cosetPrepFromZero" [L 4, L 2, L 3, L 11, L 1, L 0, L 4, L 8] MapExpr.idM)
  report "mulFromLowConst bits=4 low=2 cst=3 cstInv=11  [NEW spec, 50b5e466]" rMulLow
    (zc [("dim",64),("bits",4),("low",2),("cst",3),("cstInv",11),("regBase",0),("accBase",4),
         ("addBase",8),("x",0)])
    aenvBoth 80
    (Circ.call "mulFromLowConst" [L 4, L 2, L 3, L 11, L 0, L 4, L 8] MapExpr.idM)

/-! ## §C `ge2021Ideal` — the PROGRAM block.  ⚠ Not a gadget: its subject is `prog_def`'s `Circ`
    and its parameters arrive through the elaboration `VarEnv`, not through a `Circ.call`. -/

namespace GECensus

def reportProg (label : String) (r : SpecBlock) (c : ZCtx) (env : VarEnv) (aenv : ArrEnv)
    (fuel : Nat) (subject : Circ) : IO Unit := do
  IO.println s!"── {label}"
  IO.println s!"   requires HOLDS?  : {holdsZ geD 48 c r.requires}"
  let el := elabAt geG aenv fuel env subject
  IO.println s!"   elaborated       : hasCall={el.hasCall}"
  match Circ.cost? env aenv el with
  | none => IO.println "   ⚠ CIRCUIT REFUSED TO PRICE (cost? = none)"
  | some cst => do
      IO.println s!"   circuit          : toff={cst.toff} t={cst.t} cliff={cst.cliff} rot={cst.rot} meas={cst.meas}"
      for (k, nm) in fiveKeys do
        match specKey r k c with
        | none   => IO.println s!"     {nm}: ⚠ KEY ABSENT"
        | some s =>
            let cv := costKey cst k
            if s == cv then IO.println s!"     {nm}: spec={s}  circuit={cv}   ✓"
            else IO.println s!"     {nm}: spec={s}  circuit={cv}   ✗ DIVERGE by {cv - s}"

/-- the ONE point: `N = 9 = 3·3`, `ehD = 6`, so both Ekerå–Håstad root equations hold exactly. -/
def topVars : List (String × Int) :=
  [("dim",80),("bits",4),("cm",2),("N",9),("Ninv",9),("gSep",2),("pieceLen",2),
   ("wExp",1),("wMul",1),("W",3),("tSize",8),("numMults",5),("numWin",1),("numWinMul",4),
   ("nA",4),("ehM",3),("ehL",1),("ehD",6),
   ("pBase",0),("wBase",10),("addrZone",20),("accBase",52),("addBase",56),
   ("expWire",61),("recBase",66),("ctrl",71)]

def topEnv : VarEnv := topVars.map (fun p => (p.1, p.2.toNat))

end GECensus

open GECensus in
#eval show IO Unit from do
  IO.println "════ §C ge2021Ideal (the PROGRAM block) ════"
  reportProg "ge2021Ideal  N=9 ehD=6 numMults=5 numWinMul=4" rTop (zc topVars) topEnv
    aenvBoth 200 geTop
