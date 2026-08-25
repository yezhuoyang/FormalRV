/-
  scripts/ProbeCxLadderIndices.lean — ⚠ AXIS-1 PROBE (`nA`, the `cxIQFTRead` IQFT ladder).

  §21j left `cainxu2026`'s whole-program column refuted on two orthogonal axes.  Axis 1 is the
  readout ladder: at the admissible point the circuit reads `rot = 2` and the line reads `rot = 9`.

  A `rot` disagreement of 4.5x with a `t` disagreement of 2 is the signature of the two rails
  disagreeing about WHICH ROTATION INDICES the ladder visits (`rzCost` sends `0 ↦ Z`, `1 ↦ S`,
  `2 ↦ T`, `≥3 ↦ rot`).  So this file prints the INDEX SETS, not the totals:

    * `idxOf we na m` — the multiset of `Rz` indices the body lays down, read off the body's own
      arithmetic (`u ∈ [(m·we//na)·na, m·we + i)`, index `d = m·we + i − u`);
    * `fromIdx`       — what `crzCost` charges for that multiset, gate by gate;
    * `measured`      — what `Circ.costN?` actually charges the PARSED gadget (the ground truth);
    * `lineOld` / `lineNew` — the `resource` line's three `define`s, before and after.

  ⚠ FUEL.  An under-fuelled `elabAt` prices a plausible WRONG number and `hasCall = false` does not
  detect it, so every row is priced at THREE fuels and the invariance is printed.

  ## THE VERDICT — THE LINE WAS WRONG, TWICE, AND THE CIRCUIT NEITHER TIME

  The trip count was never the disagreement: `ladderLen` is transcribed from the body's own loop
  bounds and BOTH rails use it, so §20's `//`-valued flag was a red herring.  The disagreement is
  entirely the PER-TRIP PRICE, which is why `rot` moved 4.5x while `t` moved by 2.

    (a) `3*` where `crzCost` charges `2` — `00_GRAMMAR.md` §9.4's three-rotation ruling
        transcribed into a line that is compared against `Circ.cost?`.  The shortfall is the
        FROZEN, FILED `crzCost-undercounts-by-one-rotation` (`QParam/GateLang.lean` §9a).
    (b) `rot: 3*(Σ L)` billed the `d = 1` site as a rotation when `rzCost 2 = { t := 1 }` files it
        under `t` — a gate `tIdealRead` ALSO charged.  ★ (b) is wrong under BOTH cost models.

  ## AND THE WHOLE-PROGRAM COLUMN CLOSES — §21j's REFUTATION IS RETRACTED

  With AXIS 1 (here) and AXIS 2 (`74624d5b`, the CZ leaf price) both corrected, at §21j's own
  admissible point:

      lake env lean --run scripts/ProbeSpecPreflight.lean \
        FormalRV/Audit/CainXu2026/80_CainXu2026.prog --only cainxu2026 --points 1 [--zerotables] \
        --pin bits=4,cm=2,N=9,Ninv=9,gSep=4,pieceLen=4,lgPiece=2,wExp=1,wMul=2,W=1,numMults=3,\
              numWinMul=2,tSize=2,nA=3,pBase=0,wBase=22,accBase=300,addBase=310,ancZone=44,\
              addrZone=200,expWire=320,recBase=330,ctrlWire=340,dim=4096,recSlots=120,\
              ehM=3,ehL=0,ehD=6

      cainxu2026  AGREES   1 kept, 0 discarded   (fuel 48, GROUND, fuel-stable)
        --zerotables  toffoli 328 ‖ t 2300 ‖ clifford 1389 ‖ rot 2 ‖ meas 120   spec = circuit
        default       toffoli 328 ‖ t 2300 ‖ clifford 1545 ‖ rot 2 ‖ meas 120   spec = circuit

  ⚠ Run it BOTH ways.  `czUnlookup` counts set `Tbar` bits, so AXIS 2's half of the Clifford column
  is INVISIBLE at `Tbar ≡ 0` — the zero-table row is the one comparable with §21j's recorded
  `{t := 2300, toff := 328, cliff := 1389, rot := 2, meas := 120}`, and the default row is the one
  that actually exercises the gate AXIS 2 re-priced.
-/
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang

namespace CxLadder

prog_env cxg from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"

def ae : ArrEnv := []

def fmt : Option Cost → String
  | none   => "NONE"
  | some c => s!"t={c.t} toff={c.toff} cliff={c.cliff} rot={c.rot} meas={c.meas}"

def fmtC (c : Cost) : String := s!"t={c.t} toff={c.toff} cliff={c.cliff} rot={c.rot} meas={c.meas}"

/-- the trip count of the inner loop, TRANSCRIBED from the gadget body's own bounds. -/
def lad (we na m i : Nat) : Nat := (m * we + i) - ((m * we) / na) * na

/-- the multiset of `Rz` indices `cxIQFTRead(we, _, m, na)` lays down: for each `i < we`, trip `k`
    sits at `u = lo + k` and its index is `d = (m·we + i) − u = L − k`, i.e. `L, L−1, …, 1`. -/
def idxOf (we na m : Nat) : List (Nat × List Nat) :=
  (List.range we).map (fun i =>
    (i, ((List.range (lad we na m i)).map (fun k => lad we na m i - k))))

/-- what `crzCost` charges for that index multiset, plus the `we` Hadamards.
    `crzCost 0 = {cliff:=3}`; `crzCost j = 2·rzCost (j+1) + {cliff:=2}` otherwise, so
    `j = 1 ↦ {t:=2, cliff:=2}` and `j ≥ 2 ↦ {rot:=2, cliff:=2}`.  `j = 0` never occurs. -/
def fromIdx (we na m : Nat) : Cost :=
  ((idxOf we na m).foldl (fun acc p =>
      p.2.foldl (fun a d =>
        if d = 0 then { a with cliff := a.cliff + 3 }
        else if d = 1 then { a with t := a.t + 2, cliff := a.cliff + 2 }
        else { a with rot := a.rot + 2, cliff := a.cliff + 2 }) acc)
    ({} : Cost))
  |> (fun c => { c with cliff := c.cliff + we })

def sumL (we na m : Nat) : Nat := ((List.range we).map (fun i => lad we na m i)).sum
def sumMin1 (we na m : Nat) : Nat := ((List.range we).map (fun i => min (lad we na m i) 1)).sum
def sumMonus1 (we na m : Nat) : Nat := ((List.range we).map (fun i => lad we na m i - 1)).sum

/-- the line BEFORE:  `t = 3·Σ min(L,1)`, `rot = 3·Σ L`, `cliff = we + 2·Σ L`. -/
def lineOld (we na m : Nat) : Cost :=
  { t := 3 * sumMin1 we na m, rot := 3 * sumL we na m, cliff := we + 2 * sumL we na m }

/-- the line AFTER (= GE2021's `60_GE2021.prog`, whose column is PROVED at every width by
    `gIdealIQFT_R_count_parsed`):  `t = 2·Σ min(L,1)`, `rot = 2·Σ max(L−1,0)`. -/
def lineNew (we na m : Nat) : Cost :=
  { t := 2 * sumMin1 we na m, rot := 2 * sumMonus1 we na m, cliff := we + 2 * sumL we na m }

def readAt (f we m na : Nat) : Option Cost :=
  Circ.cost? [] ae (elabAt cxg ae f []
    (Circ.call "cxIQFTRead" [.lit we, .lit 0, .lit m, .lit na] MapExpr.idM))

def iqftAt (f we numMults na : Nat) : Option Cost :=
  Circ.cost? [] ae (elabAt cxg ae f []
    (Circ.call "cxIQFT" [.lit we, .lit 0, .lit numMults, .lit na] MapExpr.idM))

def sumOver (numMults : Nat) (g : Nat → Cost) : Cost :=
  (List.range numMults).foldl (fun a m => a + g m) ({} : Cost)

end CxLadder

open CxLadder in
#eval show IO Unit from do
  IO.println "══════════ (A) THE INDEX SETS, per `(wExp, nA, m)` ══════════"
  for we in [1, 2] do
    for na in [1, 2, 3, 4] do
      for m in [0, 1, 2] do
        let idx := idxOf we na m
        IO.println s!"  we={we} nA={na} m={m}  indices per i: {idx}"
        IO.println s!"      from-indices(crzCost) {fmtC (fromIdx we na m)}"
        IO.println s!"      measured(f=12/20/28)  {fmt (readAt 12 we m na)} | {fmt (readAt 20 we m na)} | {fmt (readAt 28 we m na)}"
        IO.println s!"      lineOLD {fmtC (lineOld we na m)}"
        IO.println s!"      lineNEW {fmtC (lineNew we na m)}"

open CxLadder in
#eval show IO Unit from do
  IO.println "══════════ (B) THE WHOLE `cxIQFT` COLUMN at nA = 1..4, numMults = 3 ══════════"
  for we in [1, 2] do
    for na in [1, 2, 3, 4] do
      let nm := 3
      IO.println s!"  we={we} nA={na} numMults={nm}"
      IO.println s!"      circuit(f=20/30/40) {fmt (iqftAt 20 we nm na)} | {fmt (iqftAt 30 we nm na)} | {fmt (iqftAt 40 we nm na)}"
      IO.println s!"      lineOLD  {fmtC (sumOver nm (lineOld we na))}"
      IO.println s!"      lineNEW  {fmtC (sumOver nm (lineNew we na))}"
