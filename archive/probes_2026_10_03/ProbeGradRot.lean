/-  Third witness for `gGradientPrep`'s `rot:` line — MEASURED on the elaborated call.
    ⚠ Imports the PARSER only, not `QParamCompose`, so a concurrent mid-write there cannot
    make this probe lie or fail for an unrelated reason. -/
import FormalRV.QParamSpec.Parser
import FormalRV.QParam.GateLang
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Core.ProgramSource
open Exercise.Parser
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang

def main : IO Unit := do
  let txt ← FormalRV.ProgramSource.readText "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  match parseChecked txt with
  | .error e => IO.println s!"REFUSED: {e}"
  | .ok f =>
    let genv := f.env
    IO.println "  g |  rot   t  cliff  |  max(0,g-3)  max(0,g-2)"
    for g in [0,1,2,3,4,5,6,7,8] do
      let env : VarEnv := [("g", g), ("gradBase", 0)]
      match Circ.cost? env [] (elabAt genv [] (g+6) env
              (Circ.call "gGradientPrep" [.var "g", .lit 0] MapExpr.idM)) with
      | some (c : Cost) => IO.println s!"  {g} | {c.rot}   {c.t}   {c.cliff}   |  {max 0 (g-3)}  {max 0 (g-2)}"
      | none   => IO.println s!"  {g} | REFUSED TO PRICE"
