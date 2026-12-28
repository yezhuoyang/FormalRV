/-
Check that the `.qppm` programs read back exactly.

For every unit in `corpusUnits` the program parses the `.qppm` text, prints the parsed program with
`Render.renderFile` and compares the result with the text byte for byte. Equality shows that the
parser drops no part of the text and that the printer writes the form on disk. A difference is
reported with its first line number and both lines.

Run: lake env lean --run scripts/lean_checks/CheckQppmRoundTrip.lean
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.SourceSpecs

/-- The units to check: every unit in `corpusUnits`. -/
def corpus : List String := corpusUnits

/-- The first index at which two lists of lines differ, with both lines. -/
def firstDiff (a b : List String) : Option (Nat × String × String) :=
  let rec go (i : Nat) : List String → List String → Option (Nat × String × String)
    | [], [] => none
    | x :: xs, y :: ys => if x == y then go (i + 1) xs ys else some (i, x, y)
    | x :: _, [] => some (i, x, "<EOF>")
    | [], y :: _ => some (i, "<EOF>", y)
  go 0 a b

def checkOne (nm : String) : IO Bool := do
  -- `resolveQppm` finds the programs under `FormalRV/Examples` and under `FormalRV/Audit`.
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
  match Parser.parseFile txt with
  | .error e =>
      IO.println s!"  FAIL  {nm}: REFUSED BY ITS OWN READER — {(e.take 90)}"
      return false
  | .ok f =>
    let back := Render.renderFile f
    let ls := txt.splitOn "\n"
    let bs := back.splitOn "\n"
    if back == txt then
      IO.println s!"  OK    {nm}: {ls.length} lines, byte-identical"
      return true
    else
      IO.println s!"  FAIL  {nm}: {ls.length} lines on disk -> {bs.length} re-rendered"
      match firstDiff ls bs with
      | none => IO.println s!"          (same lines, different trailing bytes)"
      | some (i, x, y) =>
          IO.println s!"          first divergence at line {i + 1}:"
          IO.println s!"            disk: {x}"
          IO.println s!"            back: {y}"
      return false

def main : IO Unit := do
  -- Self-test: `firstDiff` must find a changed line, a missing line and an added line, and must
  -- return `none` for equal lists.
  let selfOK :=
    firstDiff ["a", "b"] ["a", "c"] == some (1, "b", "c")
      && firstDiff ["a"] [] == some (0, "a", "<EOF>")
      && firstDiff [] ["a"] == some (0, "<EOF>", "a")
      && (firstDiff ["a", "b"] ["a", "b"]).isNone
  let verdict := if selfOK then "4/4 OK" else "FAILED"
  IO.println s!"[self-test] firstDiff sees change, truncation, growth, and equality: {verdict}"
  if !selfOK then
    IO.println "⚠ self-test FAILED — not reporting"
    return
  let mut bad := 0
  for nm in corpus do
    unless ← checkOne nm do bad := bad + 1
  IO.println ""
  if bad == 0 then
    IO.println s!"ALL {corpus.length} ARTIFACTS ROUND-TRIP EXACTLY — render (parse t) = t"
  else
    IO.println s!"⚠ {bad} of {corpus.length} ARTIFACTS DO NOT ROUND-TRIP"
