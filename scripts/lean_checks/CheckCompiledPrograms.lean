/-
Check the compiled programs of the repository, each `NAME.qppm` beside its `NAME.prog`.

Without an option, each one is read and printed again and must come back byte for byte: the parser
drops no part of the text, and the printer writes the form on disk. `QppmFile` does not hold the
`code` line, the `witness` line and the `noise` block of the header, so the comparison leaves them
out (`withoutUnheld`).

With `--rows`, every spec row is read by the library's own reader, which takes some minutes.
`SExpr.evalF` reads an undeclared function name as 0, so a row with such a name parses but states
something else than intended. `TraceNormSurface.rowOfLoc` therefore refuses a row that uses a name
which the file does not declare in its `define` lines, its `amps` line or the count functions of its
`noise` block. As a control, GE2021 is first read without these, which must give refusals. Array
parameters such as `synthEps[k]` are not checked, nor that a specification holds. A row
`ensures unspecified within ||.|| <= E` states no assertion and is counted apart: the reader knows an
unspecified row by its trace-norm bound only.

Run: lake env lean --run scripts/lean_checks/CheckCompiledPrograms.lean [--rows] [FOLDER …]
The folders are those with the programs to check; without one, it is the whole of `FormalRV`.
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.ProgramSource
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface

open FormalRV.QParamPPM FormalRV.QParamSpecPPM

/-- The compiled programs below a folder. A program stage can be a folder itself. -/
partial def compiledPrograms (folder : System.FilePath) : IO (Array System.FilePath) := do
  let mut found := #[]
  for entry in ← folder.readDir do
    match entry.path.extension with
    | some "prog" =>
        let compiled := entry.path.withExtension "qppm"
        if ← compiled.pathExists then found := found.push compiled
    | some "qppm" | some "qec" | some "sysprog" => continue
    | _ => if ← entry.path.isDir then found := found ++ (← compiledPrograms entry.path)
  return found

/-- A program's text and what the parser makes of it. -/
def readProgram (path : System.FilePath) : IO (String × QppmFile) := do
  let source ← FormalRV.ProgramSource.readText path
  match Parser.parseFile source with
  | .ok file => return (source, file)
  | .error e => throw <| IO.userError s!"{path}: {e}"

/-! ## Read and printed again -/

/-- The lines without the header parts that `QppmFile` does not hold: the `code` line, the `witness`
line, and the `noise` line with its indented lines. The blank line after each is left out too. -/
def withoutUnheld (lines : List String) : List String := Id.run do
  let mut kept := #[]
  let mut skipping := false
  for line in lines do
    if ["code ", "witness ", "noise "].any (line.startsWith ·) then skipping := true
    else if skipping && line.startsWith " " then continue
    else if skipping && line.isEmpty then skipping := false
    else
      skipping := false
      kept := kept.push line
  return kept.toList

/-- The first line number at which two lists of lines differ, with both lines. -/
def firstDifference (a b : List String) : Option (Nat × String × String) :=
  go 1 a b
where
  go (n : Nat) : List String → List String → Option (Nat × String × String)
    | [], [] => none
    | x :: xs, y :: ys => if x == y then go (n + 1) xs ys else some (n, x, y)
    | x :: _, [] => some (n, x, "<end of file>")
    | [], y :: _ => some (n, "<end of file>", y)

#guard firstDifference ["a", "b"] ["a", "c"] == some (2, "b", "c")
#guard firstDifference ["a"] [] == some (1, "a", "<end of file>")
#guard firstDifference [] ["a"] == some (1, "<end of file>", "a")
#guard firstDifference ["a", "b"] ["a", "b"] == none
#guard withoutUnheld ["code surface d=3", "", "params  n", "", "noise   a", "        b", "",
  "gadget g:", "  x"] == ["params  n", "", "gadget g:", "  x"]

/-- What a check finds in one program: a line that sums it up, and the faults. -/
structure Report where
  summary : String
  faults : Array String

/-- Whether a program comes back. -/
def readBack (path : System.FilePath) : IO Report := do
  let (source, file) ← readProgram path
  let stored := withoutUnheld (source.splitOn "\n")
  let faults := match firstDifference stored ((Render.renderFile file).splitOn "\n") with
    | none => #[]
    | some (n, x, y) => #[s!"line {n} differs\n  stored:  {x}\n  printed: {y}"]
  return { summary := s!"{stored.length} lines", faults }

/-! ## Every spec row -/

/-- A row `ensures unspecified within ||.|| <= E`. -/
def isUnspecifiedInOperatorNorm (lines : List String) : Bool :=
  lines.any fun l ↦
    (" ".intercalate ((l.splitOn " ").filter (· ≠ ""))).startsWith "ensures unspecified within ||.|| <="

#guard isUnspecifiedInOperatorNorm ["  ensures    unspecified  within ||.|| <= (x)"]
#guard !isUnspecifiedInOperatorNorm ["  ensures    unspecified  within ||Tr_anc(.)||_1 <= 2 * (x)"]
#guard !isUnspecifiedInOperatorNorm ["  ensures    {{ |0⟩_q[0, n) }}  within ||.|| <= (x)"]

/-- Read every spec row of a program. With `tables := false` the `define` lines, the `amps` line and
the `noise` block are withheld from the reader. -/
def readRows (path : System.FilePath) (tables : Bool := true) : IO Report := do
  let (source, file) ← readProgram path
  let read (row : String) :=
    if tables then TraceNormSurface.rowOfLoc source file row
    else TraceNormSurface.rowOf source { file with defines := [], amps := [] } row
  let mut faults := #[]
  let mut bounds := 0
  let mut unspecified := 0
  for (row, lines) in file.specs do
    -- a library without an entry point has rows with a `resource` clause only
    if lines.all (fun l ↦ l.isEmpty || l.trimAscii.toString.startsWith "resource") then continue
    if isUnspecifiedInOperatorNorm lines then
      unspecified := unspecified + 1
      continue
    match read row with
    | .error e => faults := faults.push s!"{row}: {e}"
    | .ok r => if r.traceNorm.isSome then bounds := bounds + 1
  let apart := if unspecified = 0 then "" else s!", {unspecified} unspecified"
  return { summary := s!"{file.specs.length} rows, {bounds} with a trace-norm bound{apart}", faults }

def main (arguments : List String) : IO UInt32 := do
  let (options, folders) := arguments.partition (·.startsWith "-")
  let check ← match options with
    | [] => pure readBack
    | ["--rows"] =>
        let control ← readRows "FormalRV/Audit/GidneyEkera2021/GE2021.qppm" (tables := false)
        if control.faults.isEmpty then
          throw <| IO.userError "GE2021 was read without its tables, so this check finds nothing"
        pure (readRows ·)
    | _ => throw <| IO.userError "usage: CheckCompiledPrograms.lean [--rows] [FOLDER …]"
  let folders := if folders.isEmpty then ["FormalRV"] else folders
  let programs := (← folders.toArray.mapM fun folder ↦ compiledPrograms ⟨folder⟩).flatten
  let mut bad := 0
  for (path, task) in ← programs.mapM fun path ↦ return (path, ← IO.asTask (check path)) do
    let report := match task.get with
      | .ok report => report
      | .error e => { summary := "", faults := #[toString e] }
    IO.println s!"{path}: {report.summary}"
    for fault in report.faults do IO.println s!"  FAULT: {fault}"
    unless report.faults.isEmpty do bad := bad + 1
  IO.println s!"{programs.size} programs, {bad} with faults"
  return if programs.isEmpty || bad > 0 then 1 else 0
