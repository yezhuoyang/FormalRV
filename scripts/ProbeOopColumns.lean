/-
  scripts/ProbeOopColumns.lean — SCRATCH PROBE for the `qclaOutOfPlace` / `qclaOutOfPlaceStd`
  resource columns.  RAIL 2 only (`Circ.cost?` on the real parse); rail 1 is symbolic.

  Question: does the ELABORATED circuit's (toff, cliff, t) equal Draper's closed forms
  `oopToff(n,lg) = 5n − 3w(n) − 3⌊log n⌋ − 1` and `oopCliffD(n) = 3n − 1` at EVERY width,
  and does the STD wrapper price identically to the general gadget?
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)

def circCost (c : Circ) : Option Cost :=
  Circ.cost? [] [] (elabAt cxGadgets [] 200 [] c)

def bw (n : Nat) : Nat := (List.range 64).foldl (fun a i => a + (n >>> i) % 2) 0

def main : IO Unit := do
  IO.println "n,lg,toff,cliff,t,stdToff,stdCliff,stdT,draperToff,draperCliff,toffOK,cliffOK,tOK,stdEq"
  for k in List.range 63 do
    let n := k + 2
    let lg := Nat.log 2 n
    let g := circCost (Circ.call "qclaOutOfPlace"
      [.lit n, .lit lg, .lit 0, .lit n, .lit 1, .lit (2*n), .lit (3*n+1)] MapExpr.idM)
    let s := circCost (Circ.call "qclaOutOfPlaceStd" [.lit n, .lit lg] MapExpr.idM)
    let dToff := 5*n - 3*(bw n) - 3*lg - 1
    let dCliff := 3*n - 1
    match g, s with
    | some c, some d =>
        IO.println s!"{n},{lg},{c.toff},{c.cliff},{c.t},{d.toff},{d.cliff},{d.t},{dToff},{dCliff},{c.toff == dToff},{c.cliff == dCliff},{c.t == 7*dToff},{c == d}"
    | _, _ => IO.println s!"{n},{lg},NONE"
  -- fuel probe: at which peel count does the Std call first price?
  IO.println "-- fuel sweep (n=5,lg=2): peels,result"
  for f in List.range 20 do
    let r := Circ.cost? [] [] (elabAt cxGadgets [] f []
      (Circ.call "qclaOutOfPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
    IO.println s!"{f},{repr r}"
  IO.println "-- fuel sweep qclaOutOfPlace (n=5,lg=2): peels,result"
  for f in List.range 20 do
    let r := Circ.cost? [] [] (elabAt cxGadgets [] f []
      (Circ.call "qclaOutOfPlace" [.lit 5, .lit 2, .lit 30, .lit 0, .lit 1, .lit 8, .lit 20]
        MapExpr.idM))
    IO.println s!"{f},{repr r}"
