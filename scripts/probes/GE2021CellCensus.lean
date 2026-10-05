/-
  scripts/probes/GE2021CellCensus.lean — ⚠ PROBE.  The CELL costs the four remaining shapes need, MEASURED.

  §10 of `ResourceProof.lean` asserts three cell costs in prose (`gIdealIQFTRead`'s inner
  `ctrl u: Rz`, `powerProductRelease`'s `H;measure;when(CZ;X)`, `ge2021UnlookPhaseup`'s
  `H;measure;when(maskedPhaseFlips;X)`).  A prose cell cost is not a measured one.

  ⚠ Standalone: re-parses the `.prog`, imports nothing from `Audit/GidneyEkera2021/`.
-/
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.FromProg

set_option autoImplicit false
set_option relaxedAutoImplicit false

open FormalRV.QParam
open FormalRV.Shor.Program.GateLang

namespace GECell

prog_env gg from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"

def tT  : Nat → Nat := fun j => (7 * j + 3) % 8
def tTb : Nat → Nat := fun j => (5 * j + 2) % 4
def ae : ArrEnv := [("T", tT), ("Tbar", tTb)]

def fmt : Option Cost → String
  | none   => "none"
  | some c => s!"toff={c.toff} t={c.t} cliff={c.cliff} rot={c.rot} meas={c.meas}"

def priceC (f : Nat) (env : VarEnv) (c : Circ) : String :=
  fmt (Circ.cost? env ae (elabAt gg ae f env c))

end GECell

-- (1) `gIdealIQFTRead`'s INNER cell — `ctrl (expWire+u): Rz(expWire+m*wExp+i, m*wExp+i-u)`.
-- §10 claims `{cliff:=2, t:=2}` at depth 1 and `{cliff:=2, rot:=2}` at depth ≥ 2.
open GECell in
#eval show IO Unit from do
  IO.println "═══ (1) the `ctrl u: Rz(t, d)` cell, by ROTATION DEPTH d ═══"
  for d in [1, 2, 3, 4, 8] do
    let cell : Circ := Circ.ctrl (.lit 0) (Circ.Rz (.lit 5) (.lit d))
    IO.println s!"   d={d}: {priceC 8 [] cell}"
  IO.println "═══ (1b) `gIdealIQFTRead` WHOLE, and its own resource identity ═══"
  -- gIdealIQFTRead(wExp, expWire, m, nA)
  for (we, m, na) in [(2,0,4),(2,1,4),(2,2,4),(4,0,4),(4,1,4)] do
    let c := Circ.call "gIdealIQFTRead" [.lit we, .lit 0, .lit m, .lit na] MapExpr.idM
    -- ladderLen(wExp,nA,m,i) = m*wExp + i - (m*wExp/nA)*nA
    let lad := fun (i : Nat) => (m*we + i) - ((m*we)/na)*na
    let tI  := 2 * ((List.range we).map (fun i => min (lad i) 1)).sum
    let rI  := 2 * ((List.range we).map (fun i => (lad i) - 1)).sum
    let cI  := we + 2 * ((List.range we).map lad).sum
    IO.println s!"   (wExp,m,nA)=({we},{m},{na}) circuit: {priceC 20 [] c}"
    IO.println s!"        spec-side tIdealRead={tI} rotIdealRead={rI} cliffIdealRead={cI}"

-- (2) `powerProductRelease`'s cell and its WHOLE cost — `cliffPPRelease(k) = 5*toffPP(k)+k+1`,
-- `measPPRelease(k) = toffPP(k)`, and `toffPP(k) = 2^k - k - 1`.
open GECell in
#eval show IO Unit from do
  IO.println "═══ (2) powerProductRelease(k, addrBase, ppBase, cb) ═══"
  for k in [1, 2, 3, 4] do
    let c := Circ.call "powerProductRelease" [.lit k, .lit 0, .lit 8, .lit 0] MapExpr.idM
    let tp := 2^k - k - 1
    IO.println s!"   k={k}: circuit {priceC 24 [] c}"
    IO.println s!"        spec-side  cliffPPRelease={5*tp + k + 1}  measPPRelease={tp}  toffPP={tp}"

-- (3) `ge2021UnlookPhaseup`'s cell — the `2*W` in `cliffUnlookup`, and the `3*czMasked` per trip.
open GECell in
#eval show IO Unit from do
  IO.println "═══ (3) ge2021UnlookPhaseup(W,posBase,posStride,segLen,segStride,kL,kH,ppLow,ppHigh,tOff,cb) ═══"
  for (w, kl, kh) in [(3,1,1),(5,2,2),(4,2,2)] do
    let c := Circ.call "ge2021UnlookPhaseup"
      [.lit w, .lit 20, .lit 1, .lit 2, .lit 3, .lit kl, .lit kh, .lit 0, .lit 4, .lit 0, .lit 0]
      MapExpr.idM
    -- czUnlookup-style: Σ i<W . Σ mL<2^kl . Σ mH<2^kh . bit(Tbar[tOff*(W*2^kl) + i*2^kl + mL], mH)
    let cz := ((List.range w).map (fun i =>
                 ((List.range (2^kl)).map (fun mL =>
                    ((List.range (2^kh)).map (fun mH => (tTb (i*2^kl + mL)) / 2^mH % 2)).sum)).sum)).sum
    IO.println s!"   (W,kL,kH)=({w},{kl},{kh}): circuit {priceC 24 [] c}"
    IO.println s!"        spec-side  2*W + 3*czUnlookup = {2*w} + 3*{cz} = {2*w + 3*cz}   meas=W={w}"
