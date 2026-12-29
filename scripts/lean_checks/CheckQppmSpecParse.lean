/-
Check that every spec row of the `.qppm` programs is read by the library's own reader.

`SExpr.evalF` reads an undeclared function name as 0, so a row with such a name parses but states
something else than intended. `TraceNormSurface.rowOfLoc` therefore refuses a row that uses a name
which the file does not declare in its `define` lines, its `amps` line or the count functions of its
`noise` block. For every spec row of every unit in `corpusUnits` the program calls this reader and
prints each refusal. It exits with 1 if a row is refused.

As a control it first reads `GE2021` without its tables, which must give refusals.

The program does not check array parameters such as `synthEps[k]`, and it does not check that a
specification holds.

It takes about five minutes.

Run: lake env lean --run scripts/lean_checks/CheckQppmSpecParse.lean
-/
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.ProgramSource
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface

open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.SourceSpecs

/-- What the reader found in one file. -/
structure Report where
  rows : Nat := 0
  /-- the rows of libraries without an entry point, which have a `resource` clause only -/
  resourceOnly : Nat := 0
  /-- the rows with both an `assumes` and an `ensures` assertion -/
  triples : Nat := 0
  /-- the rows with a trace-norm bound -/
  bounds : Nat := 0
  /-- the refused rows, each with the reader's message -/
  refused : Array (String × String) := #[]

/-- Read every spec row of a unit. With `tables := false` the `define` lines, the `amps` line and
the `noise` block are withheld from the reader. -/
def readRows (unit : String) (tables : Bool := true) : IO Report := do
  let path ← resolveQppm unit
  let source ← FormalRV.ProgramSource.readText path
  let file ← match Parser.parseFile source with
    | .ok file => pure file
    | .error e => throw <| IO.userError s!"{path}: {e}"
  let read (row : String) :=
    if tables then TraceNormSurface.rowOfLoc source file row
    else TraceNormSurface.rowOf source { file with defines := [], amps := [] } row
  let mut report : Report := {}
  for (row, lines) in file.specs do
    report := { report with rows := report.rows + 1 }
    if lines.all (fun l ↦ l.isEmpty || l.trimAscii.toString.startsWith "resource") then
      report := { report with resourceOnly := report.resourceOnly + 1 }
      continue
    match read row with
    | .error e => report := { report with refused := report.refused.push (row, e) }
    | .ok r =>
        if r.block.assumes.isSome && r.block.ensures.isSome then
          report := { report with triples := report.triples + 1 }
        if r.traceNorm.isSome then report := { report with bounds := report.bounds + 1 }
  return report

def main : IO UInt32 := do
  let control ← IO.asTask (readRows "GE2021" (tables := false))
  let reports ← corpusUnits.mapM fun unit ↦ return (unit, ← IO.asTask (readRows unit))
  let control ← IO.ofExcept control.get
  IO.println s!"control: GE2021 without its tables, {control.refused.size} of {control.rows} rows \
    refused"
  if control.refused.isEmpty then
    IO.println "the control found nothing, so the check below would show nothing"
    return 1
  let mut total : Report := {}
  for (unit, report) in reports do
    let r ← IO.ofExcept report.get
    IO.println s!"{unit}: {r.rows} rows, {r.triples} with both assertions, {r.bounds} with a \
      trace-norm bound, {r.refused.size} refused"
    for (row, e) in r.refused do IO.println s!"  {row}: {e}"
    total := { rows := total.rows + r.rows, triples := total.triples + r.triples,
               bounds := total.bounds + r.bounds,
               resourceOnly := total.resourceOnly + r.resourceOnly,
               refused := total.refused ++ r.refused }
  IO.println s!"{corpusUnits.length} files, {total.rows} rows, {total.triples} with both \
    assertions, {total.bounds} with a trace-norm bound, {total.resourceOnly} with a resource \
    clause only, {total.refused.size} refused"
  return if total.refused.isEmpty then 0 else 1
