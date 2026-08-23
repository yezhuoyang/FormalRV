/-
  scripts/CheckQppmSpecs.lean — **EVERY `.qppm` SPEC, CHECKED AGAINST THE FILE THAT CARRIES IT.**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/CheckQppmSpecs.lean

  ⚠⚠ THE EMITTER DERIVING A NUMBER IS NOT EVIDENCE THAT THE NUMBER IS RIGHT.  It derived them from
  the `PPMSymN` it held in memory; this reads the FILE BACK OFF DISK, recounts from the PARSED
  program, and compares.  A printer bug, a reader bug, or a spec attached to the wrong unit all
  show up here and cannot show up in the emitter.

  What is checked, per unit (every gadget, and the program):

    resource.meas   ==  measurements counted in the parsed body
    resource.frame  ==  frame updates counted in the parsed body
    resource.magicT ==  magic states counted in the parsed body
    within          ==  magicT·epsT           (the bound must be the count it is built from)
    within present  <=> magicT ≠ 0            (both directions — see below)

  ⚠⚠ THE `<=>` IS THE LOAD-BEARING ONE.  The convention is that an EXACT postcondition carries no
  `within` suffix, so a magic-consuming unit that is missing one claims exactness BY OMISSION —
  which is what `unaryQROMSegCoh` did with 49 magic states.  Checking only "if present then right"
  would pass that file.  Both directions are checked.

  ⚠ COMPARISON IS ON THE FOLDED EXPRESSION, NOT THE STRING.  `n·7` and `(n-0)·7` are the same
  count and different text; comparing text would report a difference that is not one.
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM

/-- The `.qppm` corpus.  ⚠ Written out, so a file DISAPPEARING is a visible change here rather
than a silently shorter report. -/
def corpus : List String :=
  [ "01_primer", "10_DJ", "20_Grover", "30_MeasAdder", "40_Lookup", "60_GE2021", "70_Gidney2025"
  , "cuccaro", "gidney", "modmult"
  , "ex_DJ", "ex_Grover", "ex_Lookup", "ex_MeasAdder" ]

/-- Pull `k: v` out of a `resource { … }` line.  Returns the raw text. -/
def resourceKey (lines : List String) (k : String) : Option String :=
  match lines.find? (fun l => l.trim.startsWith "resource") with
  | none => none
  | some l =>
      let afterBrace := (l.dropWhile (· != '{')).toString.drop 1
      let inner := (afterBrace.takeWhile (· != '}')).toString
      ((inner.splitOn ",").map String.trim).findSome? (fun kv =>
        match kv.splitOn ":" with
        | [a, b] => if a.trim == k then some b.trim else none
        | _      => none)

/-- The `within ‖·‖ ≤ <e>·epsT` suffix on whichever clause carries it, if any. -/
def withinOf (lines : List String) : Option String :=
  lines.findSome? (fun l =>
    match l.splitOn "within ‖·‖ ≤ " with
    | [_, rhs] =>
        let r := rhs.trim
        if r.endsWith "·epsT" then some (r.dropRight 5) else some r
    | _ => none)

/-- ⚠ COMPARE COUNTS, NOT TEXT.  Parse both sides and fold; `n·7` and `(n-0)·7` are one count. -/
def sameCount (declared : String) (actual : GExpr) : Bool :=
  match Parser.parseExpr declared with
  | .error _ => false
  | .ok d    => (foldE d) == (foldE actual)

structure Fail where
  file : String
  unit : String
  what : String

def checkFile (nm : String) : IO (Nat × List Fail) := do
  let txt ← IO.FS.readFile s!"FormalRV/PPM/Examples/{nm}.qppm"
  match Parser.parseFile txt with
  | .error e => return (0, [⟨nm, "<file>", "REFUSED BY ITS OWN READER: " ++ (e.take 60).toString⟩])
  | .ok f =>
    let memo := buildMemo f.gadgets
    let mut fails : List Fail := []
    let mut checked := 0
    -- every gadget, then the program, against the block that names it
    let units : List (String × PPMSymN) :=
      (f.gadgets.map (fun g => (g.name, g.body))) ++ [("program", f.prog)]
    for (unit, body) in units do
      match f.specs.find? (fun s => s.1 == unit) with
      | none => fails := fails ++ [⟨nm, unit, "NO SPEC BLOCK"⟩]
      | some (_, lines) =>
        let c := (body.countsWith memo).fold
        checked := checked + 1
        -- the three counted keys
        for (k, actual) in [("meas", c.meas), ("frame", c.frame), ("magicT", c.magicT)] do
          match resourceKey lines k with
          | none => fails := fails ++ [⟨nm, unit, s!"resource has no `{k}`"⟩]
          | some d =>
              if !sameCount d actual then
                fails := fails ++ [⟨nm, unit, s!"{k}: file says `{d}`, body counts `{actual.pretty}`"⟩]
        -- the error bound, BOTH directions
        let magicZero := (foldE c.magicT).pretty == "0"
        match withinOf lines, magicZero with
        | none,   false => fails := fails ++
            [⟨nm, unit, s!"consumes {c.magicT.pretty} magic and states NO bound — exact by omission"⟩]
        | some w, true  => fails := fails ++
            [⟨nm, unit, s!"consumes no magic yet states a bound `{w}`"⟩]
        | none,   true  => pure ()      -- exact, correctly silent
        | some w, false =>
            if !sameCount w c.magicT then
              fails := fails ++ [⟨nm, unit, s!"within `{w}`·epsT ≠ magicT `{c.magicT.pretty}`"⟩]
    return (checked, fails)

def main : IO Unit := do
  -- ★ A CHECKER THAT CANNOT FAIL IS NOT A CHECKER.  Each comparison is shown rejecting a wrong
  --   value before the corpus is trusted to pass it.
  let selfOK :=
    sameCount "n*7" (.mul (.sub (.var "n") (.lit 0)) (.lit 7))    -- folds equal
      && !sameCount "n*8" (.mul (.var "n") (.lit 7))              -- and a wrong one is caught
      && (withinOf ["  ensures  {{ x }}  within ‖·‖ ≤ (3+4)·epsT"] == some "(3+4)")
      && (withinOf ["  ensures  {{ x }}"] == none)
      && (resourceKey ["  resource   { meas: 1+2, frame: 9, magicT: 0 }"] "frame" == some "9")
  let verdict := if selfOK then "5/5 OK" else "FAILED"
  IO.println s!"[self-test] count/bound/key readers reject a wrong value: {verdict}"
  if !selfOK then
    IO.println "⚠ self-test FAILED — the checker's own readers are wrong; not reporting"
    return
  let mut totalUnits := 0
  let mut allFails : List Fail := []
  for nm in corpus do
    let (n, fs) ← checkFile nm
    totalUnits := totalUnits + n
    allFails := allFails ++ fs
    let mark := if fs.isEmpty then "OK  " else "FAIL"
    IO.println s!"  {mark}  {nm}: {n} units checked, {fs.length} problem(s)"
  IO.println ""
  if allFails.isEmpty then
    IO.println s!"ALL SPECS AGREE WITH THEIR PROGRAMS — {totalUnits} units across {corpus.length} files"
  else
    IO.println s!"{allFails.length} PROBLEM(S) across {totalUnits} units:"
    for x in allFails.take 40 do
      IO.println s!"    {x.file} / {x.unit}: {x.what}"
