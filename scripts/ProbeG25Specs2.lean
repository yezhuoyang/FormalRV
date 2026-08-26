/-
  scripts/ProbeG25Specs2.lean — SCRATCH PROBE (agent, 2026-08-25).
  Renders the `resource` list of a named spec block off `70_Gidney2025.prog`, so the
  `*_resource_is_the_parse` pins are written against the PARSE.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025.ResourceProof

partial def se : SExpr → String
  | .lit n => s!"(lit {n})"
  | .var v => s!"(var \"{v}\")"
  | .add a b => s!"(add {se a} {se b})"
  | .sub a b => s!"(sub {se a} {se b})"
  | .mul a b => s!"(mul {se a} {se b})"
  | .div a b => s!"(div {se a} {se b})"
  | .mod a b => s!"(mod {se a} {se b})"
  | .pow a b => s!"(pow {se a} {se b})"
  | .shr a b => s!"(shr {se a} {se b})"
  | .max a b => s!"(max {se a} {se b})"
  | .min a b => s!"(min {se a} {se b})"
  | .sum v bd bo => s!"(sum \"{v}\" {se bd} {se bo})"
  | .app nm args => s!"(app \"{nm}\" [{String.intercalate ", " (args.map se)}])"
  | e => s!"(OTHER {repr e})"

def dumpSpec (nm : String) : IO Unit := do
  match gDefs.find? (fun p => p.1 == nm) with
  | some (_, d) => IO.println s!"── define {nm} params={d.params}\n   {se d.body}"
  | none => IO.println s!"── define {nm}: NOT FOUND"

def main : IO Unit := do
  for nm in ["bit", "popCountBelow", "cliffBack", "cliffCondAdd", "cliffAddConstNC",
             "cliffAdd", "cliffCmp", "cliffL2Step", "cliffU2Step"] do
    dumpSpec nm
