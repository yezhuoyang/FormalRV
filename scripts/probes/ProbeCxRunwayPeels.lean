/-
  scripts/probes/ProbeCxRunwayPeels.lean — SCRATCH PROBE (delete when done).

  Measures where `qclaRunwayAdd` / `qclaRunwayAddC` actually START pricing, and what they price to,
  so §18g's numeric controls are TRANSCRIBED rather than guessed.
-/
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.ProgramProof

def priceIt (nm : String) (args : List GExpr) (f : Nat) : IO Unit :=
  IO.println s!"   {nm} @fuel {f} = {repr (Circ.cost? [] [] (elabAt cxGadgets [] f [] (Circ.call nm args MapExpr.idM)))}"

def main : IO Unit := do
  let a : List GExpr := [.lit 8, .lit 4, .lit 5, .lit 2, .lit 0, .lit 22]
  for f in [20, 21, 22, 23, 24, 25, 26] do
    priceIt "qclaRunwayAdd" a f
  for f in [22, 23, 24, 25] do
    priceIt "qclaRunwayAddC" a f
  IO.println "── piece level"
  for f in [20, 21, 22, 23] do
    priceIt "qclaPieceAdd" [.lit 5, .lit 2, .lit 0, .lit 22] f
