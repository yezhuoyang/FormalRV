import FormalRV.Audit.CompilationApproximation_2026_09_05.RecursiveQromClients
import FormalRV.QParamSpecPPM.BinaryResourceRows

/-! Print the proved capsule data using the shared specification-expression printer.
The saved-row endpoints independently parse and check the resulting files. -/

open FormalRV.QParamSpecPPM.ResourceExpressions
open FormalRV.QParamSpecPPM.BinaryRetainedResources
open FormalRV.Audit.CompilationApproximation_2026_09_05

private def row (counts : Counts) : Except String String := do
  return "resource { meas: " ++ (← render counts.meas) ++ ", frame: " ++
    (← render counts.frame) ++ ", magicT: " ++ (← render counts.magicT) ++
    ", synthEps: " ++ (← render counts.synthEps) ++ ", bound: upper }"

def main : IO Unit := do
  let entries := [
    ("Examples/Lookup/Lookup.qppm", RecursiveQromClients.lookupCapsule.operationSummary),
    ("Examples/Lookup/LookupLegacy.qppm", RecursiveQromClients.exampleCapsule.operationSummary),
    ("Audit/CainXu2026/CainXu2026.qppm", RecursiveQromClients.cainCapsule.operationSummary)]
  let mut output : Array Lean.Json := #[]
  for (path, counts) in entries do
    let units := if path.startsWith "Examples/" then
      [("unaryQROMSegCoh", counts), ("unaryQROMCoh", counts),
        ("program", ({ frame := .lit 1 } : Counts).add counts)]
      else [("unaryQROMSegCoh", counts)]
    for (unit, counts) in units do
      let rendered ← match row counts with
        | .ok text => pure text
        | .error reason => throw (IO.userError reason)
      output := output.push (Lean.Json.mkObj [("path", path), ("unit", unit), ("row", rendered)])
  IO.FS.writeFile "FormalRV/Audit/CompilationApproximation_2026_09_05/RecursiveQromRows.json"
    ((Lean.Json.arr output).pretty ++ "\n")
  IO.println "Emitted seven parametric QROM operation rows."
