/-
Check that a spec block of a `.qppm` program has the clauses of its `.prog` source.

The emitter `scripts/emitters/EmitQppmExamples.lean` copies the clauses of a source block and adds a
`resource` line, a suffix `within ||.|| <= …`, a suffix `within probability <= …` and, for an
approximate unit without a postcondition, a line `ensures    unspecified`. The program removes these
additions from every block of every unit in `corpusUnits`, compares the rest with the source block
line by line, and prints the first difference. It also counts the units whose source states both
`assumes` and `ensures`; only these have a triple that a transport theorem can use.

It compares text, not meaning. It does not know the suffix `within ||Tr_anc(.)||_1 <= …` or outcome
bounds relaxed by an error term, so it reports a block that has them as different.

Run: lake env lean --run scripts/lean_checks/CheckQppmClauseTransfer.lean
-/
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpecPPM.Surface.CompilationChecks
import FormalRV.QParamSpecPPM.Surface.SpecParse
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.Core
open FormalRV.QParamSpecPPM.SourceSpecs

/-- The units to check: every unit in `corpusUnits`. -/
def corpus : List String := corpusUnits

/-- The suffix as the emitter appends it. The two leading spaces belong to it, so that the cut
restores the source line. -/
def withinSuffix : String := "  within ||.|| <= "

/-- The line that the emitter adds to an approximate unit whose source has no `ensures`. -/
def unspecifiedEnsures : String := "  ensures    unspecified"

/-- The block without the emitter's `resource` line, `within ||.|| <=` suffixes and added `ensures`
line. `none` if the last line is not a `resource` line; such a block is malformed. -/
def stripEmitted (lines : List String) : Option (List String) :=
  match lines.reverse with
  | [] => none
  | last :: restRev =>
      if !last.trimAscii.toString.startsWith "resource" then none
      else
        let body := FormalRV.QParamSpecPPM.CompilationChecks.semanticPart restRev.reverse
        let cut := body.map (fun l =>
          match l.splitOn withinSuffix with
          | [before, _] => before
          | _           => l)
        some (cut.filter (fun l => l != unspecifiedEnsures))

/-- `stripEmitted` after a valid `within probability <=` suffix is removed. An invalid or misplaced
suffix is an error. -/
def stripEmittedChecked (pc : FormalRV.QParamSpec.Parser.PCtx)
    (lines : List String) : Except String (List String) := do
  let (cleaned, _) ← FormalRV.QParamSpecPPM.OutcomeErrorSurface.read pc lines
  match stripEmitted cleaned with
  | some result => return result
  | none => throw "block does not end in a `resource` line"
structure Fail where
  file : String
  unit : String
  what : String

/-- The `.prog` block that a unit inherits from, found in the emitter's lookup order. The main
program uses the block with the program's name, or else the block named `program`. -/
def inheritedFor (srcSpecs : List (String × List String)) (progName unit : String) :
    List String :=
  if unit == "program" then
    ((srcSpecs.find? (fun s => s.1 == progName)).map Prod.snd).getD
      (((srcSpecs.find? (fun s => s.1 == "program")).map Prod.snd).getD [])
  else ((srcSpecs.find? (fun s => s.1 == unit)).map Prod.snd).getD []

/-- Whether the source block states both `assumes` and `ensures`. `specTriple`
(`QParamMeaning.lean`) is `False` for a block that lacks one of them, so such a unit has no triple
to transfer. -/
def hasTriple (want : List String) : Bool :=
  want.any (fun l => l.trimAscii.toString.startsWith "assumes") && want.any (fun l => l.trimAscii.toString.startsWith "ensures")

/-- (units checked, units with both `assumes` and `ensures`, failures) -/
def checkFile (nm : String) : IO (Nat × Nat × List Fail) := do
  -- `resolveQppm` finds the programs under `FormalRV/Examples` and under `FormalRV/Audit`.
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
  let src ← try SourceLoad.loadProg (srcOf nm) catch e => pure s!"\x00{e}"
  if src.startsWith "\x00" || src.isEmpty then
    return (0, 0, [⟨nm, "<source>", s!"SOURCE UNREADABLE — {srcOf nm}"⟩])
  let progName :=
    match FormalRV.QParamSpec.ProgParser.parseFile src with
    | .ok pf   => pf.progName
    | .error _ => "program"
  let srcSpecs := specBlocksOf src
  match Parser.parseFile txt with
  | .error e => return (0, 0, [⟨nm, "<file>", "REFUSED BY ITS OWN READER: " ++ (e.take 60).toString⟩])
  | .ok f =>
    let .ok pc := FormalRV.QParamSpecPPM.SpecParse.pctxOf f
      | return (0, 0, [⟨nm, "<definitions>", "invalid same-file definition context"⟩])
    let mut fails : List Fail := []
    let mut checked := 0
    let mut withClauses := 0
    for (unit, lines) in f.specs do
      checked := checked + 1
      match FormalRV.QParamSpecPPM.CompilationChecks.readComplete lines with
      | .error e => fails := fails ++ [⟨nm, unit, e⟩]
      | .ok _ => pure ()
      let want := inheritedFor srcSpecs progName unit
      if hasTriple want then withClauses := withClauses + 1
      match stripEmittedChecked pc lines with
      | .error e =>
          fails := fails ++ [⟨nm, unit, e⟩]
      | .ok got =>
          if got != want then
            -- Report the first line that differs.
            let d := (got.zip want).findSome? (fun (a, b) => if a == b then none else some (a, b))
            let msg :=
              match d with
              | some (a, b) => s!"clause differs — qppm `{a}` vs prog `{b}`"
              | none        => s!"clause COUNT differs — qppm has {got.length}, prog has {want.length}"
            fails := fails ++ [⟨nm, unit, msg⟩]
    return (checked, withClauses, fails)

def main : IO Unit := do
  -- Self-test: the additions must be removed, a block without a `resource` line refused, and a
  -- changed or missing clause still reported.
  let inherited := ["  requires    0 < n", "  ensures     {{ |y⟩_q[0] }}"]
  let emittedExact := inherited ++ ["  resource   { meas: 1 }"]
  let emittedApprox :=
    ["  requires    0 < n", "  ensures     {{ |y⟩_q[0] }}" ++ withinSuffix ++ "(n·synthEps[1])"
    , "  resource   { meas: 1 }"]
  let emittedInvented :=
    ["  requires    0 < n", unspecifiedEnsures ++ withinSuffix ++ "(3)", "  resource   { meas: 1 }"]
  let outcomeText := ["  outcomes Pr[ c[0] = 0 ] = 1", "  ∧ Pr[ c[1] = 1 ] ≥ 0"]
  let checks : List (String × Bool) :=
    [ ("validated probability suffix removed",
        (stripEmittedChecked {} [outcomeText[0]!, outcomeText[1]! ++
          "  within probability <= (2^(2*dim) * eps)", "  resource { }"]).toOption ==
          some outcomeText)
    , ("malformed probability suffix refused",
        (stripEmittedChecked {} ["outcomes Pr[ c[0] = 0 ] = 1 within probability <= (",
          "resource { }"]).toOption.isNone)
    , ("misplaced probability suffix refused",
        (stripEmittedChecked {} ["ensures {{ |0⟩_q[0] }} within probability <= eps",
          "resource { }"]).toOption.isNone)
    , ("resource line removed",       stripEmitted emittedExact == some inherited)
    , ("within suffix removed",       stripEmitted emittedApprox == some inherited)
    , ("invented ensures removed",    stripEmitted emittedInvented == some ["  requires    0 < n"])
    , ("no resource line refused",    (stripEmitted ["  requires 0 < n"]).isNone)
    , ("empty block refused",         (stripEmitted []).isNone)
    , -- a changed clause must still differ
      ("mangled clause still differs",
        stripEmitted ["  requires    0 < m", "  ensures     {{ |y⟩_q[0] }}", "  resource   { }"]
          != some inherited)
    , ("dropped clause still differs",
        stripEmitted ["  ensures     {{ |y⟩_q[0] }}", "  resource   { }"] != some inherited) ]
  for (nm, ok) in checks do
    if !ok then IO.println s!"[self-test] ⚠ FAILED: {nm}"
  let selfOK := checks.all Prod.snd
  let verdict := if selfOK then s!"{checks.length}/{checks.length} OK" else "FAILED"
  IO.println s!"[self-test] the inverter strips what the emitter adds and nothing else: {verdict}"
  if !selfOK then
    IO.println "⚠ self-test FAILED — not reporting"
    return
  let mut totalUnits := 0
  let mut totalWith := 0
  let mut allFails : List Fail := []
  for nm in corpus do
    let (n, w, fs) ← checkFile nm
    totalUnits := totalUnits + n
    totalWith := totalWith + w
    allFails := allFails ++ fs
    let mark := if fs.isEmpty then "OK  " else "FAIL"
    IO.println s!"  {mark}  {nm}: {n} units, {w} with a full triple, {fs.length} problem(s)"
  IO.println ""
  if allFails.isEmpty then
    IO.println s!"EVERY `.qppm` SPEC IS ITS `.prog` SPEC, VERBATIM — {totalUnits} units, \
{totalWith} of them carrying a full assumes+ensures triple"
  else
    IO.println s!"{allFails.length} PROBLEM(S) across {totalUnits} units:"
    for x in allFails.take 40 do
      IO.println s!"    {x.file} / {x.unit}: {x.what}"
  IO.println ""
  IO.println s!"⚠ TRANSPORT CEILING: {totalWith} of {totalUnits} units have BOTH an `assumes` and \
an `ensures`,"
  IO.println s!"  so at most that many have a triple to transport.  The other \
{totalUnits - totalWith} have NO triple at all —"
  IO.println s!"  `specTriple` reads a missing `ensures` as False, not as satisfied.  A transport \
theorem cannot"
  IO.println s!"  discharge them; the `.prog` lane has to state them first."
