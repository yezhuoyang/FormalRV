/-
Check that the `.qppm` programs read back exactly.

For every unit in `corpusUnits` the program parses the `.qppm` text, prints the parsed program with
`Render.renderFile` and compares the result with the text byte for byte. Equality shows that the
parser drops no part of the text and that the printer writes the form on disk. The first difference
of a file is printed with its line number and both lines, and the program then exits with 1.

`QppmFile` does not hold the `code` line, the `witness` line and the `noise` block of the header, so
the comparison leaves them out (`withoutUnheld`).

Run: lake env lean --run scripts/lean_checks/CheckQppmRoundTrip.lean
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.SourceSpecs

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

/-- Whether a unit's program reads back exactly. -/
def readsBack (unit : String) : IO Bool := do
  let source ← FormalRV.ProgramSource.readText (← resolveQppm unit)
  match Parser.parseFile source with
  | .error e =>
      IO.println s!"{unit}: refused by the reader: {e}"
      return false
  | .ok file =>
      let stored := withoutUnheld (source.splitOn "\n")
      match firstDifference stored ((Render.renderFile file).splitOn "\n") with
      | none =>
          IO.println s!"{unit}: {stored.length} lines, identical"
          return true
      | some (n, x, y) =>
          IO.println s!"{unit}: line {n} differs\n  stored:  {x}\n  printed: {y}"
          return false

def main : IO UInt32 := do
  let results ← corpusUnits.mapM readsBack
  let bad := results.count false
  IO.println s!"{results.length} programs, {bad} do not read back"
  return if bad == 0 then 0 else 1
