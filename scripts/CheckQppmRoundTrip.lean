/-
  scripts/CheckQppmRoundTrip.lean — **DOES THE ARTIFACT SURVIVE ITS OWN READER?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmRoundTrip.lean

  ⚠⚠ THE EMITTER'S GATE WAS A TALLY, NOT A TEXT.  It compared `back.gadgets.length != gs.length`
  and wrote the file if the COUNT matched.  A reader that drops a statement inside a gadget, or a
  printer that emits a spelling the reader normalises away, keeps the gadget count exactly right —
  so the gate passed while `10_DJ` lost 8 lines, `20_Grover` 23, `40_Lookup` 28 and `cuccaro` 24.

  ★ THE FIXPOINT IS THE CHECK.  `render (parse t) == t` is decidable, needs no second printer, and
  fails loudly on every drop.  Every unit of the spec column is derived from the PARSED program, so
  until this holds the spec numbers describe a different program from the one on disk.

  This reports the FIRST divergence with its line number and both sides, which is the only form of
  the message that says what to fix.
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM

def corpus : List String :=
  [ "01_primer", "10_DJ", "20_Grover", "30_MeasAdder", "40_Lookup", "60_GE2021", "70_Gidney2025"
  , "cuccaro", "gidney", "modmult"
  , "ex_DJ", "ex_Grover", "ex_Lookup", "ex_MeasAdder" ]

/-- First index at which two line lists differ, with both sides. -/
def firstDiff (a b : List String) : Option (Nat × String × String) :=
  let rec go (i : Nat) : List String → List String → Option (Nat × String × String)
    | [], [] => none
    | x :: xs, y :: ys => if x == y then go (i + 1) xs ys else some (i, x, y)
    | x :: _, [] => some (i, x, "<EOF>")
    | [], y :: _ => some (i, "<EOF>", y)
  go 0 a b

def checkOne (nm : String) : IO Bool := do
  let txt ← IO.FS.readFile s!"FormalRV/PPM/Examples/{nm}.qppm"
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
  -- ★ A CHECK THAT CANNOT FAIL IS NOT A CHECK.  `firstDiff` is shown finding a divergence, finding
  --   a truncation, and staying silent on equal input, before any verdict below is believed.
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
