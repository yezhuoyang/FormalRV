/-
  scripts/probes/GE2021FuelLadder.lean — ⚠ PROBE.  THE FUEL EACH OPEN COLUMN MUST BE STATED AT.

  `unaryQROMSegCoh` is recursive, so every column above it inherits a DEPTH-DEPENDENT fuel.  §15
  states it at `off + 6·d + 14`.  This measures what each composite actually needs, and applies the
  trustworthiness test the QROM fuel probe established: a hand-picked fuel is only trustworthy if
  the resulting cost is INVARIANT under perturbing the loop-variable bindings in the env.  An
  under-fuelled `elabAt` leaves a cell's loop variable free and `cost?` reads a free variable as 0 —
  a WRONG `some`, not a refusal.

  ⚠ Standalone; imports nothing from `Audit/GidneyEkera2021/`.
-/
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang

namespace GEFuel

prog_env gg from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"

def ae : ArrEnv := [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 2) % 4)]

def fmt : Option Cost → String
  | none   => "none"
  | some c => s!"toff={c.toff} t={c.t} cliff={c.cliff} rot={c.rot} meas={c.meas}"

/-- the perturbation set: every loop variable that appears anywhere in this artifact's bodies. -/
def perturb : List VarEnv :=
  [[], [("i",2)], [("j",2)], [("k",2)], [("m",2)], [("p",2)], [("S",2)], [("mL",1)], [("mH",1)],
   [("i",1),("j",1),("k",1),("m",1),("p",1),("S",1),("mL",1),("mH",1)]]

/-- ★ TRUSTWORTHY = ground, priced, and INVARIANT under every perturbation of the loop bindings. -/
def trust (f : Nat) (c : Circ) : Option Cost × Bool × Bool :=
  let el := elabAt gg ae f [] c
  let base := Circ.cost? [] ae el
  let inv := perturb.all (fun e => Circ.cost? e ae el == base)
  (base, !el.hasCall, inv)

def ladder (label : String) (lo hi : Nat) (c : Circ) : IO Unit := do
  IO.println s!"── {label}"
  let mut firstSome : Option Nat := none
  let mut lastBad : Option Nat := none
  let mut badList : List Nat := []
  let final := (trust hi c).1
  for f in List.range (hi - lo + 1) do
    let fu := lo + f
    let (cst, ground, inv) := trust fu c
    if cst.isSome && firstSome.isNone then firstSome := some fu
    -- ⚠ "trustworthy" is NOT upward-closed, so the FLOOR is the last fuel that is still WRONG,
    --   plus one — not the first fuel that happens to be right.
    if !(cst.isSome && ground && inv && cst == final) then
      lastBad := some fu
      badList := badList ++ [fu]
  IO.println s!"  -> first `some`                    = {firstSome}"
  IO.println s!"  -> fuels that are NOT trustworthy  = {badList}"
  IO.println s!"  -> SAFE FLOOR (last bad + 1)       = {lastBad.map (fun x => x + 1)}"
  IO.println s!"  -> settled cost (at fuel {hi})     = {fmt final}"

end GEFuel

open GEFuel in
#eval show IO Unit from do
  IO.println "═══ THE FUEL LADDER — first `some` vs first TRUSTWORTHY fuel ═══"
  -- unaryQROMSegCoh at d = 2 (the §15c point): §15's formula gives off + 6·2 + 14 = 26
  ladder "unaryQROMSegCoh d=2   (§15 formula: 6d+14 = 26)" 0 40
    (Circ.call "unaryQROMSegCoh"
      [.lit 2, .lit 3, .lit 0, .lit 4, .lit 20, .lit 1, .lit 2, .lit 3, .lit 30, .lit 5,
       .lit 0, .lit 0] MapExpr.idM)
  -- ge2021Unlookup: NOT recursive — a fixed numeral should do
  ladder "ge2021Unlookup W=3 w=2" 0 40
    (Circ.call "ge2021Unlookup"
      [.lit 3, .lit 20, .lit 1, .lit 2, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0, .lit 0]
      MapExpr.idM)
  -- gLaRunwayAt w=2: contains unaryQROMSegCoh at d=w
  ladder "gLaRunwayAt w=2" 0 48
    (Circ.call "gLaRunwayAt"
      [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
       .lit 18, .lit 0, .lit 0] MapExpr.idM)
  ladder "gLaRunwayAt w=3 (depth moves by 1)" 0 56
    (Circ.call "gLaRunwayAt"
      [.lit 3, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 13, .lit 16, .lit 18, .lit 0,
       .lit 24, .lit 0, .lit 0] MapExpr.idM)
  ladder "gLaRwAtLoaded wExp=1 wMul=1 (w=2)" 0 56
    (Circ.call "gLaRwAtLoaded"
      [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 28,
       .lit 0, .lit 0, .lit 0, .lit 30, .lit 0, .lit 0] MapExpr.idM)
  ladder "gMultiplyAddRwLoaded numWinMul=4 (w=2)" 0 60
    (Circ.call "gMultiplyAddRwLoaded"
      [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
       .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM)
  ladder "gModExpIdealLoaded numMults=2 (w=2)" 0 64
    (Circ.call "gModExpIdealLoaded"
      [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
       .lit 56, .lit 2, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM)
  ladder "gIdealIQFT (2,0,3,4)" 0 32
    (Circ.call "gIdealIQFT" [.lit 2, .lit 0, .lit 3, .lit 4] MapExpr.idM)
  ladder "cosetPrepFromZero bits=4 cm=2" 0 40
    (Circ.call "cosetPrepFromZero" [.lit 4, .lit 2, .lit 3, .lit 11, .lit 1, .lit 0, .lit 4, .lit 8]
      MapExpr.idM)

-- ⚠⚠ A FORMULA FROM ONE POINT IS A STORY.  Every floor above is re-measured at a SECOND width, so
--   the `6·w + k` shapes below are fitted to two points each, not one.
open GEFuel in
#eval show IO Unit from do
  IO.println "═══ SECOND WIDTH — the floors, re-measured ═══"
  ladder "ge2021Unlookup W=5 w=4" 0 40
    (Circ.call "ge2021Unlookup"
      [.lit 5, .lit 20, .lit 1, .lit 2, .lit 3, .lit 4, .lit 0, .lit 4, .lit 8, .lit 1, .lit 0]
      MapExpr.idM)
  ladder "gLaRunwayAt w=4" 0 64
    (Circ.call "gLaRunwayAt"
      [.lit 4, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 14, .lit 18, .lit 22, .lit 0,
       .lit 30, .lit 0, .lit 0] MapExpr.idM)
  ladder "gLaRwAtLoaded wExp=1 wMul=2 (w=3)" 0 64
    (Circ.call "gLaRwAtLoaded"
      [.lit 1, .lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 34,
       .lit 0, .lit 0, .lit 0, .lit 36, .lit 0, .lit 0] MapExpr.idM)
  ladder "gIdealIQFT (4,0,2,4)" 0 32
    (Circ.call "gIdealIQFT" [.lit 4, .lit 0, .lit 2, .lit 4] MapExpr.idM)

-- the two `Loaded` composites at a second width — so every `6·w + k` below rests on two points.
open GEFuel in
#eval show IO Unit from do
  IO.println "═══ SECOND WIDTH — the two `Loaded` composites ═══"
  ladder "gMultiplyAddRwLoaded numWinMul=2 wMul=2 (w=3)" 0 64
    (Circ.call "gMultiplyAddRwLoaded"
      [.lit 1, .lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 60,
       .lit 0, .lit 0, .lit 0, .lit 1, .lit 2, .lit 8, .lit 61, .lit 0] MapExpr.idM)
  ladder "gModExpIdealLoaded numMults=2 numWinMul=2 wMul=2 (w=3)" 0 68
    (Circ.call "gModExpIdealLoaded"
      [.lit 1, .lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 60,
       .lit 64, .lit 2, .lit 1, .lit 2, .lit 8, .lit 62, .lit 0, .lit 1] MapExpr.idM)
