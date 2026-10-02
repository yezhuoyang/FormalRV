import FormalRV.QParamPPM.ClosedBranchScoping
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.ProgramSource

/-! Runtime diagnostics on actual saved recursion. These results are not universal
quantum, resource or SSA certificates. Only depth is specialized; other parameters remain
symbolic, as do loops and table-dependent branches. -/

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang

def main : IO Unit := do
  for path in ["FormalRV/Examples/Lookup/Lookup.qppm",
      "FormalRV/Examples/Lookup/LookupLegacy.qppm",
      "FormalRV/Audit/CainXu2026/CainXu2026.qppm",
      "FormalRV/Audit/GidneyEkera2021/GE2021.qppm"] do
    let .ok file := Parser.parseFile (← FormalRV.ProgramSource.readText path)
      | throw (IO.userError s!"cannot parse {path}")
    let some gadget := file.gadgets.find? (fun g ↦ g.name == "unaryQROMSegCoh")
      | throw (IO.userError s!"no QROM gadget in {path}")
    for d in [0, 1, 2, 3] do
      let args := gadget.params.map fun p ↦ if p == "d" then GExpr.lit d else .var p
      let body := QParamPPMAST.call gadget.name args MapExpr.idM
      let result := ClosedBranchScoping.inlineCallsScoped file.gadgets 512 body
      IO.println s!"QROM\t{path}\tdepth={d}\t{if result.isSome then "accepted" else "refused"}"
    if path.startsWith "FormalRV/Examples/Lookup/" then
      for d in [0, 1, 2, 3] do
        let body := file.prog.substEWithAvoid [] [("d", .lit d)]
        let result := ClosedBranchScoping.inlineCallsScoped file.gadgets 512 body
        IO.println s!"PROGRAM\t{path}\tdepth={d}\t{if result.isSome then "accepted" else "refused"}"
