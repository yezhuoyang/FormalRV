/-
  scripts/ProbeG25Cz.lean — SCRATCH PROBE: what does one `CZ` (a `ctrl` around `Rz _ 0`) cost,
  and what does `maskedPhaseFlips` cost at a tiny width against a known `Tbar`?
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

def main : IO Unit := do
  let cz : Circ := Circ.ctrl (.lit 0) (Circ.Rz (.lit 1) (.lit 0))
  IO.println s!"one CZ            = {repr (Circ.cost? [] [] cz)}"
  IO.println s!"elab 1 CZ         = {repr ((elabAt gGadgets [] 3 [] cz).costN? 0 [] [])}"
  let tb : Nat → Nat := fun i => i
  let aenv : ArrEnv := [("Tbar", tb)]
  for k in [2, 3, 4] do
    let call : Circ := Circ.call "maskedPhaseFlips"
      [.lit 1, .lit k, .lit 0, .lit 8, .lit 0] MapExpr.idM
    IO.println s!"mpf kL=1 kH={k}    = {repr ((elabAt gGadgets aenv 8 [] call).costN? 0 [] aenv)}"
